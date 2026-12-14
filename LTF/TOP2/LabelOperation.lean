import LTF.TOP2.LanguageRecord
import LTF.H6.Names
import LTF.A.ArithmeticNum
import LTF.A.Bits
import LTF.A.Block

/-!
# One arithmetic lookup for a finite collection of projected queries

The edge table is a separate ambient argument. Its finite construction
uses standard natural numbers and arbitrary propositional edge tests.
The label stores only its arity, full syntax and projected tail.
One table works for every listed label and every pair of edge inputs.

The formula has an interpretation at arbitrary internal codes. The
agreement with an edge proved here is at the numerals of its finite
codes. No hypothesis identifies this table with selected trial data.
-/
namespace LTF.TOP2.LabelOperation
open Laver.Arith LTF.A.Model
open LTF.E.FGConsumer (Query)
open LTF.F.Signs (Raw Edge)

variable {V : Type} {m n w : Nat}

/-- The constructor tag of an atom is followed by its relation
symbol and the complete ordered list of its argument positions. -/
def rawCode {m : Nat} : Raw m → Nat
  | .atom k xs => A.Code.cons 0 (A.Code.cons k (A.Code.pack (xs.map Fin.val)))
  | .neg p => A.Code.cons 1 (rawCode p)
  | .both p q => A.Code.cons 2 (A.Code.cons (rawCode p) (rawCode q))
  | .ex p => A.Code.cons 3 (rawCode p)

private theorem indices (xs : List (Fin m)) :
    ∀ ys : List (Fin m), xs.map Fin.val = ys.map Fin.val → xs = ys := by
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons] at h
      obtain ⟨e,f⟩ := List.cons.inj h
      rw [Fin.ext e,ih ys f]

theorem rawCode_inj (p : Raw m) : ∀ q : Raw m, rawCode p = rawCode q → p = q := by
  induction p with
  | atom k xs =>
    intro q h
    cases q <;> simp only [rawCode] at h <;> rw [A.Code.cons_inj] at h
    · obtain ⟨e,f⟩ := A.Code.cons_inj.mp h.2
      rw [e,indices _ _ (A.Code.pack_inj.mp f)]
    · cases h.1
    · cases h.1
    · cases h.1
  | neg p ih =>
    intro q h
    cases q <;> simp only [rawCode] at h <;> rw [A.Code.cons_inj] at h
    · cases h.1
    · rw [ih _ h.2]
    · cases h.1
    · cases h.1
  | both p q ih jh =>
    intro u h
    cases u <;> simp only [rawCode] at h <;> rw [A.Code.cons_inj] at h
    · cases h.1
    · cases h.1
    · obtain ⟨e,f⟩ := A.Code.cons_inj.mp h.2
      rw [ih _ e,jh _ f]
    · cases h.1
  | ex p ih =>
    intro q h
    cases q <;> simp only [rawCode] at h <;> rw [A.Code.cons_inj] at h
    · cases h.1
    · cases h.1
    · cases h.1
    · rw [ih _ h.2]

def tailCode (v : Fin m → Fin w) : Nat :=
  A.Env.code (fun i => (v i).val)

theorem tailCode_inj {v u : Fin m → Fin w} (h : tailCode v = tailCode u) : v = u := by
  funext i
  apply Fin.ext
  have e := congrArg (fun k => A.Code.get k i.val) h
  simpa only [tailCode,A.Env.get_code] using e

/-- A choice of source chart can be fixed independently of each edge. -/
def payloadWith (encode : V → Nat) (g : Query V) : Nat :=
  A.Code.cons g.n (A.Code.cons (rawCode g.expr) (A.Env.code (encode ∘ g.tail)))

def payload (g : Query (Fin w)) : Nat := payloadWith Fin.val g

theorem payload_inj {g q : Query (Fin w)} (h : payload g = payload q) : g = q := by
  obtain ⟨a,p,v⟩ := g
  obtain ⟨b,u,t⟩ := q
  change A.Code.cons a (A.Code.cons (rawCode p) (tailCode v)) =
    A.Code.cons b (A.Code.cons (rawCode u) (tailCode t)) at h
  obtain ⟨e,f⟩ := A.Code.cons_inj.mp h
  subst b
  obtain ⟨i,j⟩ := A.Code.cons_inj.mp f
  rw [rawCode_inj p u i,tailCode_inj j]

/-! ## A common table for every parameter assignment of the eleven tests -/

private def tails (w : Nat) : (m : Nat) → List (Fin m → Fin w)
  | 0 => [Fin.elim0]
  | m+1 => (List.ofFn (fun i : Fin w => i)).flatMap fun x =>
      (tails w m).map (F.Signs.push x)

private theorem mem_tails (v : Fin m → Fin w) : v ∈ tails w m := by
  induction m with
  | zero =>
    rw [tails]
    exact List.mem_cons.mpr (.inl (funext fun i => Fin.elim0 i))
  | succ m ih =>
    let u := fun i : Fin m => v i.succ
    rw [tails]
    refine List.mem_flatMap.mpr ⟨v 0,List.mem_ofFn.mpr ⟨v 0,rfl⟩,
      List.mem_map.mpr ⟨u,ih u,?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

section Tests
open LTF.B.ZFHelpers (span)
open LTF.E.FGConsumer (Names)
variable {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}
variable (N : Names D hp V) (e : Edge V)

/-- For this edge the syntax list and target width fix the entire
workload before any assignment, separating bound or input is given. -/
def workload : List (Query (Fin e.width)) :=
  Interface.rawTableMatrices.flatMap fun p =>
    (tails e.width (span p + 3)).map fun v => ⟨span p + 3,RecordCuts.expression N p,v⟩

theorem ofTail_mem (p : B.Fm) (h : p ∈ Interface.rawTableMatrices)
    (v : Fin (span p + 3) → Fin e.width) :
    (⟨span p + 3,RecordCuts.expression N p,v⟩ : Query (Fin e.width)) ∈ workload N e := by
  unfold workload
  exact List.mem_flatMap.mpr ⟨p,h,List.mem_map.mpr ⟨v,mem_tails v,rfl⟩⟩

theorem projected_mem (p : B.Fm) (h : p ∈ Interface.rawTableMatrices)
    (θ : Nat → V) (b : V) :
    RecordView.project e (RecordCuts.query N p θ b) ∈ workload N e :=
  ofTail_mem N e p h (e.extend ∘ (RecordCuts.query N p θ b).tail)

end Tests

/-- A single address space for the entire workload. -/
def address (query x y : Nat) := A.Code.cons query (A.Code.cons x y)

private def largest : List (Query (Fin w)) → Nat
  | [] => 0
  | g :: gs => max (payload g) (largest gs)

private theorem bounded {g : Query (Fin w)} (gs : List (Query (Fin w))) (h : g ∈ gs) :
    payload g ≤ largest gs := by
  induction gs with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

private theorem cons_mono {a b c d : Nat} (h : a ≤ c) (k : b ≤ d) :
    A.Code.cons a b ≤ A.Code.cons c d :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 2 k))

private def extent (gs : List (Query (Fin w))) := address (largest gs) w w + 1

private theorem below {g : Query (Fin w)} {gs : List (Query (Fin w))}
    (h : g ∈ gs) (x y : Fin w) : address (payload g) x.val y.val < extent gs :=
  Nat.lt_succ_of_le (cons_mono (bounded gs h)
    (cons_mono (Nat.le_of_lt x.isLt) (Nat.le_of_lt y.isLt)))

private def positive (e : Edge V) (gs : List (Query (Fin e.width))) (i : Nat) :=
  ∃ g ∈ gs, ∃ x y : Fin e.width, i = address (payload g) x.val y.val ∧
    RecordView.test e g x y

/-- The entire finite workload is given before choosing either input
of the operation. The edge predicate itself need not be computable. -/
noncomputable def edgeCode (e : Edge V) (gs : List (Query (Fin e.width))) : Nat :=
  Classical.choose (A.bit_comprehension (positive e gs) (extent gs))

theorem edge_bit (e : Edge V) (gs : List (Query (Fin e.width)))
    (g : Query (Fin e.width)) (u v : Fin e.width) (hg : g ∈ gs) :
    A.HasBit (edgeCode e gs) (address (payload g) u.val v.val) ↔
      RecordView.test e g u v := by
  have spec := Classical.choose_spec (A.bit_comprehension (positive e gs) (extent gs))
  refine (spec.2 _ (below hg u v)).trans ?_
  constructor
  · rintro ⟨q,_,x,y,h,t⟩
    unfold address at h
    obtain ⟨a,b⟩ := A.Code.cons_inj.mp h
    obtain ⟨c,d⟩ := A.Code.cons_inj.mp b
    rw [payload_inj a,Fin.ext c,Fin.ext d]
    exact t
  · exact fun t => ⟨g,hg,u,v,rfl,t⟩

/-- The decoder is a fixed object-language formula. The table and
the old payload occupy separate argument positions. -/
def read (table query x y : Term n) : Form n :=
  H6.Names.Code.digit table (G.UnitPA.pack query (G.UnitPA.pack x y))

variable {M : Type} [Ops M]

theorem sat_read_iff (ρ : Fin n → M) (table query x y : Term n) :
    sat ρ (read table query x y) ↔
      bit (val ρ table) (pair (val ρ query) (pair (val ρ x) (val ρ y))) := by
  rw [read,H6.Names.Code.sat_digit] <;> rfl

variable [IsPA M]

/-- The digit witnesses are bounded by standard numerals, so even
in a nonstandard model they themselves must be standard. -/
theorem bit_num (s i : Nat) : bit (num s : M) (num i) ↔ A.HasBit s i := by
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    rw [← numeral] at ha
    rw [← num_pow] at hb
    obtain ⟨q,hq,rfl⟩ := lt_num_iff.mp ha
    obtain ⟨r,hr,rfl⟩ := lt_num_iff.mp hb
    rw [← num_pair,← num_add,num_inj] at e
    exact ⟨q,hq,r,hr,e⟩
  · rintro ⟨q,hq,r,hr,e⟩
    refine ⟨num q,?_,num r,?_,?_⟩
    · rw [← numeral]
      exact num_lt.mpr hq
    · rw [← num_pow]
      exact num_lt.mpr hr
    · rw [← num_pair,← num_add,num_inj]
      exact e

theorem sat_read (ρ : Fin n → M) (e : Edge V) (gs : List (Query (Fin e.width)))
    (g : Query (Fin e.width)) (u v : Fin e.width) (table query x y : Term n)
    (te : val ρ table = num (edgeCode e gs)) (qe : val ρ query = num (payload g))
    (xe : val ρ x = num u.val) (ye : val ρ y = num v.val) (hg : g ∈ gs) :
    sat ρ (read table query x y) ↔ RecordView.test e g u v := by
  rw [sat_read_iff,te,qe,xe,ye,← num_pair,← num_pair,bit_num]
  exact edge_bit e gs g u v hg

#print axioms rawCode_inj
#print axioms payload_inj
#print axioms ofTail_mem
#print axioms projected_mem
#print axioms edge_bit
#print axioms sat_read_iff
#print axioms sat_read
end LTF.TOP2.LabelOperation
