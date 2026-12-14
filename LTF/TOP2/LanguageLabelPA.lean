import LTF.TOP2.LanguageLabel
import LTF.TOP2.LabelOperation
import LTF.E.ComparePA
import LTF.L1.Clock
import LTF.L1.Rows

/-!
# PA readback of a query payload on the original trial

The stored name pairs the checked descriptor with one syntax and
parameter code. The table is a separate argument of the reader. It
is quantified after the name has been chosen. The original eight
parameters, including the trial and the count, retain their order.

Both geometric cells are bottom. Their two finite labels are arbitrary
inputs of the table, so a zero left cell does not force the two labels
to agree. The old visit still uses columns 3 and 4, marker 1, anchor 2
and the answer column k+147 of that trial.
-/
namespace LTF.TOP2.LabelPA
open Laver.Arith LTF.A.Model
open LTF.E.Coded.PAQuery (env short pack descriptor input answerM)
open LTF.E.FGConsumer (Query Names)
open LTF.D.Internal.Supply (trial5 slots)
open LTF.L1.Rows (un atUn)
open LTF.I.Lines (Reading)
variable {M V : Type} [Ops M] {n : Nat}

/-- The operation code and its three arguments in the order expected
by the signed finite lookup. -/
def operation : Form 4 :=
  LabelOperation.read (.var 3) (.var 2) (.var 1) (.var 0)

def args (t q x y : M) : Fin 4 → M :=
  ext y (ext x (ext q (fun _ => t)))

def scene (ρ : Fin 8 → M) (q z t k x y : M) : Fin 14 → M :=
  ext y (ext x (ext k (ext t (ext z (ext q ρ)))))

private def four (a b c d : Fin n) : Laver.Arith.Sub 4 n :=
  Fin.cases (.var a) (Fin.cases (.var b) (Fin.cases (.var c) (fun _ => .var d)))

private theorem sat_four (ρ : Fin n → M) (f : Form 4) (a b c d : Fin n) :
    sat ρ (f.sub (four a b c d)) ↔ sat (args (ρ d) (ρ c) (ρ b) (ρ a)) f := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ f)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) k <;> rfl

/-- The two newest slots are Z and the payload q. -/
def name (old : Form 9) : Form 10 :=
  .ex (.and (.eq (.var 1) (G.UnitPA.pack (.var 0) (.var 2))) (un 3 old 0))

theorem sat_name (ρ : Fin 8 → M) (q z : M) (old : Form 9) :
    sat (ext z (ext q ρ)) (name old) ↔
      ∃ a, z = pair a q ∧ sat (ext a ρ) old := by
  rw [name,sat_ex]
  apply exists_congr
  intro a
  rw [sat_and,atUn 3] <;> rfl

/-- After opening the two components of Z, the observation uses the
old descriptor and the very same k. Only the cell fields are zero. -/
private def cellRead (old : Form 12) : Form 16 :=
  old.sub (Fin.cases (.num 0) (Fin.cases (.num 0)
    (Fin.cases (.var 4) (Fin.cases (.var 1) (fun i => .var (param 8 i))))))

private theorem sat_cellRead (ρ : Fin 8 → M) (q z t k x y a b : M) (old : Form 12) :
    sat (ext b (ext a (scene ρ q z t k x y))) (cellRead old) ↔
      sat (env ρ a k (num 0) (num 0)) old := by
  rw [cellRead,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ old)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  refine Fin.cases ?_ (fun m => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) m <;> rfl

/-- Slots before decoding are y,x,k,table,Z,q. The reader does not
inspect the original q. It obtains that field solely by unpacking Z. -/
def read (old : Form 12) (op : Form 4) : Form 14 :=
  .ex (.ex (.and (.eq (.var 6) (G.UnitPA.pack (.var 1) (.var 0)))
    (.and (cellRead old) (op.sub (four 2 3 0 5)))))

private theorem opens (ρ : Fin 8 → M) (q z t k x y : M) (old : Form 12) (op : Form 4) :
    sat (scene ρ q z t k x y) (read old op) ↔
      ∃ a b, z = pair a b ∧ sat (env ρ a k (num 0) (num 0)) old ∧
        sat (args t b x y) op := by
  rw [read,sat_ex]
  apply exists_congr
  intro a
  rw [sat_ex]
  apply exists_congr
  intro b
  rw [sat_and,sat_and,sat_cellRead,sat_four] <;> rfl

def scope (old : Form 11) : Form 14 := un 6 (L1.Clock.bot old) 2

theorem sat_scope (ρ : Fin 8 → M) (q z t k x y : M) (old : Form 11) :
    sat (scene ρ q z t k x y) (scope old) ↔ sat (short ρ k (num 0) (num 0)) old := by
  rw [scope,atUn 6,L1.Clock.bot,sat_inst,sat_inst] <;> rfl

/-- A single packed record, before any table code, query time or
assignment is supplied. The right side of the equivalence uses the
independently supplied q in slot 5. -/
def law (op : Form 4) : Form 8 :=
  .all (.ex (.and (name E.Coded.record)
    (.all (.all (.all (.all (.imp (scope E.Coded.restriction.scope)
      (.iff (read E.Coded.restriction.read op) (op.sub (four 0 1 5 3))))))))))

variable [IsPA M]

theorem fixed (ρ : Fin 8 → M) {d : E.Coded.Data M} (trial : ρ 3 = pack d)
    (q z : M) :
    sat (ext z (ext q ρ)) (name E.Coded.record) ↔ z = pair (descriptor d) q := by
  rw [sat_name]
  constructor
  · rintro ⟨a,eq,h⟩
    rwa [← (E.Coded.PAQuery.fixed ρ trial a).mp h]
  · exact fun eq => ⟨descriptor d,eq,(E.Coded.PAQuery.fixed ρ trial _).mpr rfl⟩

theorem unpack (ρ : Fin 8 → M) (q z t k x y : M) (old : Form 12) (op : Form 4) :
    sat (scene ρ q (pair z q) t k x y) (read old op) ↔
      sat (env ρ z k (num 0) (num 0)) old ∧ sat (args t q x y) op := by
  rw [opens]
  constructor
  · rintro ⟨a,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact h
  · exact fun h => ⟨z,q,rfl,h⟩

/-- Use the original checked query at the two bottom cells. The
observation is made at answerM k, with no replacement trial. -/
private theorem zeroAnswer (σ : Fin 33 → M) (ok : sat σ slots.checked)
    (ρ : Fin 8 → M) (trial : ρ 3 = pack (input σ)) (count : ρ 4 = val σ slots.count)
    (k : M) (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope) :
    sat (env ρ (descriptor (input σ)) k (num 0) (num 0)) E.Coded.restriction.read := by
  have ready := E.Coded.PAQuery.getScope ρ trial k (num 0) (num 0) hk
  rw [count] at ready
  let τ := ext (answerM k) (env ρ (descriptor (input σ)) k (num 0) (num 0))
  rw [I.Query.read,sat_inst]
  change sat τ E.Coded.readAt
  apply (E.Coded.PAQuery.usingFixed ρ trial k (num 0) (num 0) (answerM k)
    (E.Coded.membership (E.Coded.fields 13) (.var 8) (.var 10) (.var 9))).mpr
  exact (E.Coded.PAQuery.sat_member σ ok (k := k)
    (E.Coded.PAQuery.bind (input σ) τ) (E.Coded.fields 13)
    (.var 8) (.var 10) (.var 9) rfl rfl ready).mpr (.inl ⟨rfl,rfl⟩)

/-- A readback applies to every stored label satisfying the test, even
when the table, the time and the inputs are nonstandard. -/
theorem atName (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (q z t k x y : M) (stored : sat (ext z (ext q ρ)) (name E.Coded.record))
    (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope) (op : Form 4) :
    sat (scene ρ q z t k x y) (read E.Coded.restriction.read op) ↔
      sat (args t q x y) op := by
  obtain ⟨σ,ok,trial,count⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  have eq := (fixed ρ trial q z).mp stored
  rw [eq,unpack,and_iff_right (zeroAnswer σ ok ρ trial count k hk)]

theorem ofTrial {Γ : Context 8} (tr : Proof Γ trial5.lift.lift.lift) (op : Form 4) :
    Proof Γ (law op) := by
  apply I.consequence
  intro R _ _ ρ ctx
  have h := soundCtx tr ρ ctx
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ h
  intro q
  let z := pair (descriptor (input σ)) q
  have stored := (fixed ρ trial q z).mpr rfl
  rw [sat_ex]
  refine ⟨z,(sat_and ..).mpr ⟨stored,?_⟩⟩
  intro t k x y hs
  have hk := (sat_scope ρ q z t k x y E.Coded.restriction.scope).mp hs
  apply (sat_iff ..).mpr
  exact (atName ρ h q z t k x y stored hk op).trans
    (sat_four (scene ρ q z t k x y) op 0 1 5 3).symm

/-- The same selected line and original eight slots. -/
theorem selected (r : Reading) : Proof r.selected (law operation) := by
  apply ofTrial
  rw [E.Coded.context_eq]
  exact E.Coded.selectedTrial _ _ _ _ _ _ _ _

/-- The operation on arbitrary PA codes is precisely this digit test.
No finite-length or standard-code premise is used here. -/
theorem bitAt (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (q z t k x y : M) (stored : sat (ext z (ext q ρ)) (name E.Coded.record))
    (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope) :
    sat (scene ρ q z t k x y) (read E.Coded.restriction.read operation) ↔
      bit t (pair q (pair x y)) :=
  (atName ρ tr q z t k x y stored hk operation).trans
    (LabelOperation.sat_read_iff (args t q x y) (.var 3) (.var 2) (.var 1) (.var 0))

/-- A finite edge supplies a particular code for a list fixed before
the assignment is chosen. The same table works for every pair x,y. -/
theorem projected (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (e : F.Signs.Edge V) (gs : List (Query (Fin e.width))) (g : Query V)
    (hg : RecordView.project e g ∈ gs) (u v : Fin e.width)
    (q z t k x y : M) (stored : sat (ext z (ext q ρ)) (name E.Coded.record))
    (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope)
    (te : t = num (LabelOperation.edgeCode e gs))
    (qe : q = num (LabelOperation.payload (RecordView.project e g)))
    (xe : x = num u.val) (ye : y = num v.val) :
    sat (scene ρ q z t k x y) (read E.Coded.restriction.read operation) ↔
      RecordView.test e (RecordView.project e g) u v :=
  (atName ρ tr q z t k x y stored hk operation).trans
    (LabelOperation.sat_read (args t q x y) e gs (RecordView.project e g) u v
      (.var 3) (.var 2) (.var 1) (.var 0) te qe xe ye hg)

/-! A fixed block of parameter names occupies the first n slots of
the finite alphabet. Its numerical indices stay fixed as the target
width changes. All current inputs use the disjoint suffix. -/

def sourceSlot (m : Nat) (i : Fin n) : Fin (n+m) := ⟨i.val,by omega⟩

def current (m : Nat) (i : Fin n) : Fin (m+n) := ⟨m+i.val,by omega⟩

def decode (e : F.Signs.Edge V) (ι : Fin n → V) (i : Fin (n+e.width)) : Fin e.width :=
  if h : i.val < n then e.extend (ι ⟨i.val,h⟩) else ⟨i.val-n,by omega⟩

private theorem decode_source (e : F.Signs.Edge V) (ι : Fin n → V) (i : Fin n) :
    decode e ι (sourceSlot e.width i) = e.extend (ι i) := by
  unfold decode
  split
  · rfl
  · rename_i h
    exact (h i.isLt).elim

private theorem decode_current (e : F.Signs.Edge V) (ι : Fin n → V) (i : Fin e.width) :
    decode e ι (current n i) = i := by
  have h : ¬ n + i.val < n := by omega
  unfold decode
  split
  · rename_i hit
    exact (h hit).elim
  · apply Fin.ext
    change n + i.val - n = i.val
    omega

/-- Reindex the tests of the actual finite edge. No new test sign is
chosen. All observations factor through the same decoding map. -/
def withNames (e : F.Signs.Edge V) (ι : Fin n → V) : F.Signs.Edge V where
  width := n + e.width
  act x := current n (e.act x)
  extend x := current n (e.extend x)
  test := fun {_} f ρ b => e.test f (decode e ι ∘ ρ) b
  coherent := fun a b => e.coherent a b

def original (ι : Fin n → V) (g : Query (Fin n)) : Query V :=
  ⟨g.n,g.expr,ι ∘ g.tail⟩

def liftQuery (m : Nat) (g : Query (Fin n)) : Query (Fin (n+m)) :=
  ⟨g.n,g.expr,sourceSlot m ∘ g.tail⟩

theorem same_code (m : Nat) (g : Query (Fin n)) :
    LabelOperation.payload (liftQuery m g) = LabelOperation.payload g := rfl

private theorem arguments (e : F.Signs.Edge V) (ι : Fin n → V) (g : Query (Fin n))
    (u v : Fin e.width) :
    decode e ι ∘ (liftQuery e.width g).args (current n u) (current n v) =
      (RecordView.project e (original ι g)).args u v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact decode_current e ι u
  refine Fin.cases ?_ (fun l => ?_) j
  · exact decode_current e ι v
  exact decode_source e ι (g.tail l)

theorem same_test (e : F.Signs.Edge V) (ι : Fin n → V) (g : Query (Fin n))
    (u v : Fin e.width) :
    RecordView.test (withNames e ι) (liftQuery e.width g) (current n u) (current n v) ↔
      RecordView.test e (RecordView.project e (original ι g)) u v := by
  exact iff_of_eq (congrArg
    (fun δ : Fin (g.n+2) → Fin e.width => e.test g.expr δ true)
    (arguments e ι g u v))

/-- The code q is that of the original finite block. It does not
depend on the width, the projected labels or the current assignment. -/
theorem sourceAt (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (ι : Fin n → V) (g : Query (Fin n)) (e : F.Signs.Edge V)
    (gs : List (Query (Fin (n+e.width)))) (hg : liftQuery e.width g ∈ gs)
    (u v : Fin e.width) (q z t k x y : M)
    (stored : sat (ext z (ext q ρ)) (name E.Coded.record))
    (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope)
    (te : t = num (LabelOperation.edgeCode (withNames e ι) gs))
    (qe : q = num (LabelOperation.payload g))
    (xe : x = num (n+u.val)) (ye : y = num (n+v.val)) :
    sat (scene ρ q z t k x y) (read E.Coded.restriction.read operation) ↔
      RecordView.test e (RecordView.project e (original ι g)) u v := by
  have old : q = num (LabelOperation.payload (liftQuery e.width g)) := by
    rw [same_code]
    exact qe
  have test := LabelOperation.sat_read (args t q x y) (withNames e ι) gs
    (liftQuery e.width g) (current n u) (current n v)
    (.var 3) (.var 2) (.var 1) (.var 0) te old xe ye hg
  exact (atName ρ tr q z t k x y stored hk operation).trans (test.trans (same_test e ι g u v))

variable {R : Type} {T : F.Trials R} {p : F.Cond}
  {D : T.Tasks} {hp : T.live p}

/-- A held sign for the old query reaches this actual arithmetic
lookup. Neither the geometric zero projection nor the operation
lookup uses the sign as an input. -/
theorem held (N : Names D hp V) (ι : Fin n → V) (g : Query (Fin n))
    (w : R) (good : T.good w) (link : T.holds w (N.link N.zero (N.h N.zero)))
    (v : V) (j : Bool)
    (body : T.holds w ((N.tags (original ι g)).body (N.h N.zero) v j))
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (q z t k : M) (stored : sat (ext z (ext q ρ)) (name E.Coded.record))
    (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope)
    (gs : List (Query (Fin (n+(N.schedule.edge w).width))))
    (hg : liftQuery (N.schedule.edge w).width g ∈ gs)
    (te : t = num (LabelOperation.edgeCode (withNames (N.schedule.edge w) ι) gs))
    (qe : q = num (LabelOperation.payload g)) :
    let e := N.schedule.edge w
    sat (scene ρ q z t k (num (n+(e.act N.zero).val)) (num (n+(e.extend v).val)))
      (read E.Coded.restriction.read operation) ↔ j = true := by
  let e := N.schedule.edge w
  have ans := sourceAt ρ tr ι g e gs hg (e.act N.zero) (e.extend v)
    q z t k (num (n+(e.act N.zero).val)) (num (n+(e.extend v).val))
    stored hk te qe rfl rfl
  exact ans.trans (RecordView.bodySign N (original ι g) v j w good link body)

/-- Every original query has a fixed ordered parameter block. Its
expression and its arity are preserved literally. -/
def pattern (g : Query V) : Query (Fin g.n) := ⟨g.n,g.expr,id⟩

theorem recover (g : Query V) : original g.tail (pattern g) = g := by
  cases g
  rfl

/-- Each of the eleven matrices has an actual packed name before
the table lookup time or the queried label is supplied. The finite
table ranges over every listed matrix and every projected tail.
Here the geometry comes from ρ and the signed evidence from w. -/
theorem cutName (N : Names D hp V)
    (a : B.Fm) (ha : a ∈ Interface.rawTableMatrices) (η : Nat → V) (b : V)
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift) :
    let g := RecordCuts.query N a η b
    let q : M := num (LabelOperation.payload (pattern g))
    ∃ z, sat (ext z (ext q ρ)) (name E.Coded.record) ∧
      ∀ w, T.good w → T.holds w (N.link N.zero (N.h N.zero)) →
      ∀ k, sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
      ∀ v j, T.holds w ((N.tags g).body (N.h N.zero) v j) →
        let e := N.schedule.edge w
        let u := withNames e g.tail
        let t : M := num (LabelOperation.edgeCode u (LabelOperation.workload N u))
        sat (scene ρ q z t k (num (g.n+(e.act N.zero).val)) (num (g.n+(e.extend v).val)))
          (read E.Coded.restriction.read operation) ↔ j = true := by
  let g := RecordCuts.query N a η b
  let q : M := num (LabelOperation.payload (pattern g))
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  let z := pair (descriptor (input σ)) q
  have stored := (fixed ρ trial q z).mpr rfl
  refine ⟨z,stored,?_⟩
  intro w good link k hk v j body
  let e := N.schedule.edge w
  let u := withNames e g.tail
  let gs := LabelOperation.workload N u
  let t : M := num (LabelOperation.edgeCode u gs)
  have hg : liftQuery e.width (pattern g) ∈ gs :=
    LabelOperation.ofTail_mem N u a ha (sourceSlot e.width)
  have marked : T.holds w ((N.tags (original g.tail (pattern g))).body (N.h N.zero) v j) := by
    rw [recover]
    exact body
  exact held N g.tail (pattern g) w good link v j marked ρ tr q z t k stored hk gs hg rfl rfl

#print axioms fixed
#print axioms selected
#print axioms bitAt
#print axioms projected
#print axioms same_code
#print axioms sourceAt
#print axioms held
#print axioms cutName
end LTF.TOP2.LabelPA
