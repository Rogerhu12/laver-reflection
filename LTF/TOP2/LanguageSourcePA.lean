import LTF.TOP2.LanguageLabelPA
import LTF.TOP2.LabelBounds
import LTF.TOP2.LanguageSigns

/-!
# The old parameter block in PA and its projection on one edge

The payload contains the original names, which can be nonstandard
PA values. Its code is fixed before the edge and the right input.
At each edge a finite list specifies the visible queries. A bounded
arithmetic graph projects their original codes to the finite codes
used by the edge. The graph has no totality requirement outside this
list. The table of edge tests is independent of this projection.
-/
namespace LTF.TOP2.SourcePA
open Laver.Arith LTF.A.Model
open LTF.E.FGConsumer (Query Names)
open LTF.E.Coded.PAQuery (short descriptor input)
open LTF.D.Internal.Supply (trial5)
open LTF.F.Signs (Edge)
open LabelOperation (payload edgeCode)
variable {M V : Type} [Ops M] {n : Nat}

/-- All tail values are stored in order, including repeats. -/
def block : {n : Nat} → (Fin n → M) → M
  | 0, _ => num 0
  | n+1, v => pair (v 0) (block (fun i : Fin n => v i.succ))

def code (a : V → M) (g : Query V) : M :=
  pair (num g.n) (pair (num (LabelOperation.rawCode g.expr)) (block (a ∘ g.tail)))

variable [IsPA M]

theorem block_inj {v u : Fin n → M} (eq : block v = block u) : v = u := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [block] at eq
    obtain ⟨h,t⟩ := pair_inj eq
    have rest := ih t
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · exact congrFun rest j

theorem code_inj {a : V → M} (inj : ∀ {x y}, a x = a y → x = y) {g h : Query V}
    (eq : code a g = code a h) : g = h := by
  obtain ⟨i,p,u⟩ := g
  obtain ⟨j,q,v⟩ := h
  change pair (num i) (pair (num (LabelOperation.rawCode p)) (block (a ∘ u))) =
    pair (num j) (pair (num (LabelOperation.rawCode q)) (block (a ∘ v))) at eq
  obtain ⟨e,rest⟩ := pair_inj eq
  have ij : i = j := num_inj.mp e
  subst j
  obtain ⟨first,last⟩ := pair_inj rest
  have pq := LabelOperation.rawCode_inj p q (num_inj.mp first)
  have both : a ∘ u = a ∘ v := block_inj last
  have uv : u = v := funext fun k => inj (congrFun both k)
  rw [pq,uv]

private theorem block_num (v : Fin n → Nat) :
    block (num ∘ v : Fin n → M) = num (A.Env.code v) := by
  induction n with
  | zero => simp only [block,A.Env.code,List.ofFn_zero,A.Code.pack]
  | succ n ih =>
    let t := fun i : Fin n => v i.succ
    change pair (num (v 0)) (block (num ∘ t)) = (num (A.Env.code v) : M)
    rw [ih t]
    simp only [A.Env.code,List.ofFn_succ,A.Code.pack,num_pair,t]

theorem code_num (a : V → Nat) (g : Query V) :
    code (num ∘ a : V → M) g = num (LabelOperation.payloadWith a g) := by
  change pair (num g.n : M) (pair (num (LabelOperation.rawCode g.expr))
    (block (num ∘ (a ∘ g.tail)))) = _
  rw [block_num,LabelOperation.payloadWith,num_pair,num_pair]

section Graph
variable {U : Type}

/-- A finite graph with arbitrary PA values in both coordinates. -/
private def graph (f g : U → M) : List U → M → M → Prop
  | [], x, _ => ¬ x = x
  | u :: us, x, y => (x = f u ∧ y = g u) ∨ graph f g us x y

omit [IsPA M] in
private theorem graph_definable (f g : U → M) (us : List U) :
    Definable₂ (graph f g us) := by
  induction us with
  | nil =>
    change Definable₂ (fun x _ : M => ¬ x = x)
    definable
  | cons u us ih =>
    change Definable₂ (fun x y => (x = f u ∧ y = g u) ∨ graph f g us x y)
    exact dp_or (dp_and (dp_eq (dt_var 0) (dt_const (f u)))
      (dp_eq (dt_var 1) (dt_const (g u)))) ih

omit [Ops M] [IsPA M] in
private theorem graph_iff (f g : U → M) (us : List U) (x y : M) :
    graph f g us x y ↔ ∃ u ∈ us, x = f u ∧ y = g u := by
  induction us with
  | nil => simp [graph]
  | cons u us ih =>
    rw [graph,ih]
    constructor
    · rintro (h | ⟨v,hv,h⟩)
      · exact ⟨u,.head _,h⟩
      · exact ⟨v,.tail _ hv,h⟩
    · rintro ⟨v,hv,h⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl h
      · exact .inr ⟨v,hv,h⟩

private theorem bound (f g : U → M) (us : List U) :
    ∃ B, ∀ u ∈ us, lt (f u) B ∧ lt (g u) B := by
  induction us with
  | nil =>
    refine ⟨num 0,?_⟩
    intro u h
    cases h
  | cons u us ih =>
    obtain ⟨B,b⟩ := ih
    refine ⟨pair (pair (f u) (g u)) B,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _),
        lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _)⟩
    · exact ⟨lt_trans (b v hv).1 (snd_lt_pair _ _),lt_trans (b v hv).2 (snd_lt_pair _ _)⟩

/-- Every output below B for a visible source is uniquely determined.
A projected output need not identify a unique source. -/
theorem finiteGraph (f g : U → M) (inj : ∀ {x y}, f x = f y → x = y) (us : List U) :
    ∃ B s, lt s (pow (num 2) (pair B B)) ∧
      ∀ u ∈ us, lt (f u) B ∧ lt (g u) B ∧
        ∀ y, lt y B → (mark s (f u) y ↔ y = g u) := by
  obtain ⟨B,b⟩ := bound f g us
  obtain ⟨s,hs,h⟩ := square (graph_definable f g us) B
  refine ⟨B,s,hs,?_⟩
  intro u hu
  obtain ⟨x,y⟩ := b u hu
  refine ⟨x,y,?_⟩
  intro z hz
  rw [h _ _ x hz,graph_iff]
  constructor
  · rintro ⟨v,_,eq,out⟩
    rw [inj eq]
    exact out
  · exact fun e => ⟨u,hu,rfl,e⟩

end Graph

/-- Ambient slots are the edge table, projection graph, query bound
and input bound. The remaining slots are the source code and inputs.
The lookup first projects the old name, then reads the edge table. -/
def relay : Form 7 :=
  .ex (.and (.lt (.var 0) (.var 6))
    (.and (H6.Names.Code.digit (.var 5) (G.UnitPA.pack (.var 3) (.var 0)))
      (LabelOperation.read (.var 4) (.var 0) (.var 2) (.var 1))))

def data (v s B W : M) : Fin 4 → M := ext v (ext s (ext B (fun _ => W)))

omit [IsPA M] in
theorem sat_relay (v s B W q x y : M) :
    sat (ext y (ext x (ext q (data v s B W)))) relay ↔
      ∃ i, lt i B ∧ mark s q i ∧ bit v (pair i (pair x y)) := by
  rw [relay,sat_ex]
  apply exists_congr
  intro i
  rw [sat_and,sat_and,H6.Names.Code.sat_digit,LabelOperation.sat_read_iff] <;> rfl

/-- A single table of the composite operation at arbitrary internal
bounds. The output is chosen before the original query or either
input. The projection condition is needed only at the queried code. -/
theorem reindex (v s B W : M) :
    ∃ t : M, lt t (pow (num 2) (pair B (pair W W))) ∧
      ∀ q i, lt q B → lt i B → (∀ j, lt j B → (mark s q j ↔ j = i)) →
      ∀ x y, lt x W → lt y W →
        (bit t (pair q (pair x y)) ↔ bit v (pair i (pair x y))) := by
  obtain ⟨t,ht,read⟩ := LabelOperation.internal (data v s B W)
    (.var 2) (.var 3) (.var 3) relay
  refine ⟨t,ht,?_⟩
  intro q i hq hi proj x y hx hy
  refine (read q x y).trans ?_
  rw [sat_relay]
  constructor
  · rintro ⟨_,_,_,j,hj,hit,answer⟩
    rwa [← (proj j hj).mp hit]
  · exact fun answer => ⟨hq,hx,hy,i,hi,(proj i hi).mpr rfl,answer⟩

private theorem edge_bit (e : Edge V) (gs : List (Query (Fin e.width)))
    (g : Query (Fin e.width)) (hg : g ∈ gs) (x y : Fin e.width) :
    bit (num (edgeCode e gs) : M)
      (pair (num (payload g)) (pair (num x.val) (num y.val))) ↔ RecordView.test e g x y := by
  rw [← num_pair,← num_pair,LabelOperation.bit_num]
  exact LabelOperation.edge_bit e gs g x y hg

/-- The projection graph is bounded just on the visible queries.
The finite target workload may contain other expressions and tails.
All visible source queries and all finite input pairs share t. -/
theorem table (a : V → M) (inj : ∀ {x y}, a x = a y → x = y) (visible : List (Query V))
    (e : Edge V) (gs : List (Query (Fin e.width)))
    (seen : ∀ g ∈ visible, RecordView.project e g ∈ gs) :
    ∃ B s t : M, lt s (pow (num 2) (pair B B)) ∧
      lt t (pow (num 2) (pair B (pair (num e.width) (num e.width)))) ∧
      ∀ g ∈ visible, lt (code a g) B ∧
        (∀ i, lt i B → (mark s (code a g) i ↔ i = num (payload (RecordView.project e g)))) ∧
        ∀ x y : Fin e.width,
          bit t (pair (code a g) (pair (num x.val) (num y.val))) ↔
            RecordView.test e (RecordView.project e g) x y := by
  let dest := fun g => (num (payload (RecordView.project e g)) : M)
  have mono : ∀ {g h}, code a g = code a h → g = h := by
    intro g h eq
    exact code_inj inj eq
  obtain ⟨B,s,hs,proj⟩ := finiteGraph (code a) dest mono visible
  obtain ⟨t,ht,lookup⟩ := reindex (num (edgeCode e gs)) s B (num e.width)
  refine ⟨B,s,t,hs,ht,?_⟩
  intro g hg
  obtain ⟨hsrc,hdst,hp⟩ := proj g hg
  refine ⟨hsrc,hp,?_⟩
  intro x y
  have get := lookup (code a g) (dest g) hsrc hdst hp
    (num x.val) (num y.val) (num_lt.mpr x.isLt) (num_lt.mpr y.isLt)
  exact get.trans (edge_bit e gs (RecordView.project e g) (seen g hg) x y)

variable {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}

def Visible (N : Names D hp V) (g : Query V) :=
  ∃ f ∈ Interface.rawTableMatrices, ∃ θ b, g = RecordCuts.query N f θ b

/-- This is a read of the packed PA name, with the edge's two
numerical input labels and a separately supplied table. -/
def observation (N : Names D hp V) (a : V → M) (ρ : Fin 8 → M)
    (Z : Query V → M) (k : M) (w : R) (t : M) (g : Query V) (v : V) :=
  let e := N.schedule.edge w
  sat (LabelPA.scene ρ (code a g) (Z g) t k
    (num (e.act N.zero).val) (num (e.extend v).val))
    (LabelPA.read E.Coded.restriction.read LabelPA.operation)

theorem names (a : V → M) (inj : ∀ {x y}, a x = a y → x = y) (ρ : Fin 8 → M)
    (tr : sat ρ trial5.lift.lift.lift) :
    ∃ Z : Query V → M, (∀ {g h}, Z g = Z h → g = h) ∧
      ∀ g, sat (ext (Z g) (ext (code a g) ρ)) (LabelPA.name E.Coded.record) := by
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  refine ⟨fun g => pair (descriptor (input σ)) (code a g),?_,?_⟩
  · intro g h eq
    exact code_inj inj (pair_inj eq).2
  · intro g
    exact (LabelPA.fixed ρ trial (code a g) _).mpr rfl

/-- One table per edge and finite list, independent of the query
time, the visible query selected from the list, and the input v.
The geometry and the signed diagram keep their original roles. -/
theorem onEdge (N : Names D hp V) (a : V → M) (inj : ∀ {x y}, a x = a y → x = y)
    (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (Z : Query V → M)
    (old : ∀ g, sat (ext (Z g) (ext (code a g) ρ)) (LabelPA.name E.Coded.record))
    (visible : List (Query V)) (admitQuery : ∀ g ∈ visible, Visible N g) (w : R) :
    ∃ t, ∀ g ∈ visible, ∀ k, sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope →
      ∀ v j, T.good w → T.holds w (N.link N.zero (N.h N.zero)) →
        T.holds w ((N.tags g).body (N.h N.zero) v j) →
          (observation N a ρ Z k w t g v ↔ j = true) := by
  let e := N.schedule.edge w
  have seen : ∀ g ∈ visible, RecordView.project e g ∈ LabelOperation.workload N e := by
    intro g hg
    obtain ⟨f,hf,θ,b,rfl⟩ := admitQuery g hg
    exact LabelOperation.projected_mem N e f hf θ b
  obtain ⟨_,_,t,_,_,lookup⟩ := table a inj visible e (LabelOperation.workload N e) seen
  refine ⟨t,?_⟩
  intro g hg k hk v j good link body
  have h := (lookup g hg).2.2 (e.act N.zero) (e.extend v)
  have read := LabelPA.bitAt ρ tr (code a g) (Z g) t k
    (num (e.act N.zero).val) (num (e.extend v).val) (old g) hk
  exact read.trans (h.trans (RecordView.bodySign N g v j w good link body))

private theorem eventual (N : Names D hp V) (g : Query V) (v : V) (P : R → Prop)
    (compare : ∀ w j, T.good w → T.holds w (N.link N.zero (N.h N.zero)) →
      T.holds w ((N.tags g).body (N.h N.zero) v j) → (P w ↔ j = true)) :
    F.Bounded.Stable (D.run c hp)
      (fun w => P w ↔ N.diagram.sat g.expr (g.args (N.h N.zero) v)) := by
  obtain ⟨i,link⟩ := D.stable (N.linked N.zero)
  obtain ⟨j,answer⟩ := RecordSigns.settles N g.expr (g.args (N.h N.zero) v)
  refine ⟨max i j,?_⟩
  intro l hl w hw
  have fixed := link l (Nat.le_trans (Nat.le_max_left _ _) hl) w hw
  have reads := answer l (Nat.le_trans (Nat.le_max_right _ _) hl) w hw
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    have neg := (N.diagram.total g.expr (g.args (N.h N.zero) v)).resolve_left no
    cases (compare w false hw.1 fixed ((reads false).mpr neg)).mp yes
  · exact fun pos => (compare w true hw.1 fixed ((reads true).mpr pos)).mpr rfl

/-- Choose actual old names and the clock at the selected PA line.
For every visible list, a single family of tables now serves all its
queries. The stabilization stage may depend on the current input.
This constructs the observed relation. It gives no identification
of the new PA reader with the schedule's raw relation symbol. -/
theorem selected (N : Names D hp V) (rows : G.Rows N.mem)
    (a : V → M) (inj : ∀ {x y}, a x = a y → x = y)
    (r : I.Lines.Reading) (ρ : Fin 8 → M) (ctx : SatCtx ρ r.selected)
    (window : Proof r.selected L1.Clock.visit) :
    ∃ Z : Query V → M, (∀ {g h}, Z g = Z h → g = h) ∧
      (∀ g, sat (ext (Z g) (ext (code a g) ρ)) (LabelPA.name E.Coded.record)) ∧
      ∃ k, sat (ext k ρ) L1.Clock.late ∧
        sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope ∧
        ∀ visible : List (Query V), (∀ g ∈ visible, Visible N g) →
          ∃ t : R → M, ∀ f θ b, RecordCuts.query N f θ b ∈ visible →
            ∀ v, F.Bounded.Stable (D.run c hp) (fun w =>
              observation N a ρ Z k w (t w) (RecordCuts.query N f θ b) v ↔
                N.mem v b ∧ B.Fm.Holds N.mem (B.Fm.setAt θ 0 v) f) := by
  have trial : Proof r.selected trial5.lift.lift.lift := by
    rw [E.Coded.context_eq]
    exact E.Coded.selectedTrial _ _ _ _ _ _ _ _
  have tr := soundCtx trial ρ ctx
  obtain ⟨Z,one,old⟩ := names a inj ρ tr
  have time := soundCtx window ρ ctx
  rw [L1.Clock.visit,sat_ex] at time
  obtain ⟨k,ok⟩ := time
  rw [sat_and,L1.Clock.bot,sat_inst,sat_inst] at ok
  have hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope := ok.2
  refine ⟨Z,one,old,k,ok.1,hk,?_⟩
  intro visible allowed
  have existsTable := onEdge N a inj ρ tr Z old visible allowed
  let t := fun w => Classical.choose (existsTable w)
  refine ⟨t,?_⟩
  intro f θ b hg v
  let g := RecordCuts.query N f θ b
  have stable := eventual N g v (fun w => observation N a ρ Z k w (t w) g v)
    (fun w j => Classical.choose_spec (existsTable w) g hg k hk v j)
  obtain ⟨l,late⟩ := stable
  exact ⟨l,fun m hm w hw => (late m hm w hw).trans
    (RecordCuts.query_iff N rows f θ b (N.h N.zero) v)⟩

#print axioms code_inj
#print axioms code_num
#print axioms finiteGraph
#print axioms reindex
#print axioms table
#print axioms names
#print axioms onEdge
#print axioms selected
end LTF.TOP2.SourcePA
