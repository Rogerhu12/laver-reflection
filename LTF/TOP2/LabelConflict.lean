import LTF.TOP2.LabelRuns

/-!
# A fixed source conflict on the selected line

The eight original slots provide the checked descriptor and its
bottom-cell read at time 165. The query is paired with that descriptor
by LabelPA.name. The two bit tables are additional arguments of
LabelPA.scene. Neither table is asserted to be stored in the trial.

A negative closed test fixes the matrix, parameters and one disagreeing
input before either table bound is chosen. The equality history, link,
read and body signs form the original Transfer batch. Every sufficiently
late scheduled realization carries this batch with the negative test.
-/
namespace LTF.TOP2.LabelConflict
open Laver.Arith LTF.A.Model
open LTF.E.FGConsumer (Names Query env3)
open LTF.E.Coded.PAQuery (env short descriptor input openTrial8)
open LTF.E.Transfer (Tags)
open LTF.D.Internal.Supply (trial5)
open LTF.L1.Rows (edge)
open LTF.TOP2.Interface (rawTableMatrices RawTableSeparation)
open LTF.TOP2.RecordCuts (query)
open LTF.TOP2.LabelHistory (source register)
open LTF.TOP2.LabelRuns (Seen)
variable {M R : Type} [Ops M] {T : F.Trials R} {c : F.Cond}
  {D : T.Tasks} {hp : T.live c} (N : Names D hp M)

/-- These are the original four tags, with just the registered history. -/
noncomputable def batch (d : M) (g : Query M) (y : M) (i j : Bool) : F.Cond :=
  ((register N d).tags g).batch (source d g) N.zero y (N.h N.zero) i j

noncomputable def event (d : M) (g : Query M) (y : M) (i j : Bool) : F.Cond :=
  RecordSigns.tag N false :: batch N d g y i j

structure Fault (d : M) (g : Query M) (b y : M) (i j : Bool) : Prop where
  different : i ≠ j
  read : N.mem y (source d g) ↔ i = true
  body : N.diagram.sat g.expr (g.args (N.h N.zero) y) ↔ j = true
  bound : j = true → N.mem y b
  picked : ∀ t ∈ event N d g y i j, D.picked c hp t

private theorem positive {m : Nat} {f : F.Signs.Raw m} {σ : Fin m → M} {i : Bool}
    (h : N.diagram.mark f σ i) : N.diagram.sat f σ ↔ i = true := by
  cases i with
  | true => exact iff_of_true h rfl
  | false => exact iff_of_false (fun a => N.diagram.clash (N.diagram.oppose a) h) (by decide)

private theorem readPicked {g : Query M} {z y : M} {i j : Bool}
    (h : RecordSigns.Conflict N g z y i j) :
    D.picked c hp ((N.tags g).read z N.zero y i) := by
  obtain ⟨_,s,late⟩ := h
  obtain ⟨k,marks⟩ := RecordSigns.settles N N.atom3 (env3 z N.zero y)
  obtain ⟨w,run⟩ := D.many c hp (max s k)
  have rd := (late _ (Nat.le_max_left s k) w run).2.1
  exact (N.correct N.atom3 (env3 z N.zero y) i).mpr ((marks _ (Nat.le_max_right s k) w run i).mp rd)

theorem fixed (rows : G.Rows N.mem) (bad : ¬ RawTableSeparation N.mem) :
    ∃ p ∈ rawTableMatrices, ∃ (θ : Nat → M) (b : M),
      ∀ d : M, ∃ y i j, Fault N d (query N p θ b) b y i j := by
  obtain ⟨p,listed,θ,b,fail⟩ := RecordSigns.conflictOfFailure N rows bad
  let g := query N p θ b
  have no : ¬ N.diagram.sat (RecordSigns.test N) (fun _ => N.zero) :=
    fun pos => bad ((RecordSigns.selected N rows).mp pos)
  have neg : D.picked c hp (RecordSigns.tag N false) :=
    (N.correct (RecordSigns.test N) (fun _ => N.zero) false).mpr
      ((N.diagram.total (RecordSigns.test N) (fun _ => N.zero)).resolve_left no)
  refine ⟨p,listed,θ,b,fun d => ?_⟩
  let z := source d g
  obtain ⟨y,i,j,hit⟩ := fail z
  have rd := readPicked N hit
  have bd := RecordSigns.Conflict.pickedBody N hit
  have sign := positive N ((N.correct g.expr (g.args (N.h N.zero) y) j).mp bd)
  refine ⟨y,i,j,hit.1,(N.atom_iff z N.zero y).symm.trans
    (positive N ((N.correct N.atom3 (env3 z N.zero y) i).mp rd)),sign,?_,?_⟩
  · exact fun yes => ((RecordCuts.query_iff N rows p θ b (N.h N.zero) y).mp (sign.mpr yes)).1
  · intro t ht
    simp only [event,batch,Tags.batch,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact neg
    · exact (LabelHistory.picked N rows d g z).mpr rfl
    · exact N.linked N.zero
    · exact rd
    · exact bd

namespace Fault
variable {N} {d b y : M} {i j : Bool} {g : Query M} (h : Fault N d g b y i j)
include h

/-- The cutoff concerns all realizations of the actual schedule stage.
At that same length they realize the original condition and the event. -/
theorem late :
    ∃ l, ∀ k, l ≤ k → ∀ w, D.run c hp k w →
      T.realizes c k w ∧ T.realizes (event N d g y i j) k w := by
  obtain ⟨l,seen⟩ := D.gather c hp (event N d g y i j) h.picked
  have start : (D.stage c hp 0).val = c := D.unique (D.graph c hp 0) .start
  refine ⟨l,fun k hk w run => ⟨⟨run.1,run.2.1,?_⟩,run.1,run.2.1,?_⟩⟩
  · intro t ht
    apply run.2.2 t
    apply D.mono c hp (Nat.zero_le k)
    rwa [start]
  · exact fun t ht => run.2.2 t (D.mono c hp hk (seen ht))

/-- Even one finite inspection for this particular input would force
agreement, provided its range includes the requested old domain. -/
theorem noInspection :
    ¬ ∃ q : E.Transfer.Inspection, (N.mem y b → q.inside) ∧
      q.response i ∧ (q.inside → q.evaluated j) := by
  rintro ⟨q,scope,resp,ev⟩
  rcases resp with ⟨inside,rd⟩|⟨out,eq⟩
  · exact h.different (q.agree inside rd (ev inside))
  · have yes : j = true := by
      cases j
      · exact False.elim (h.different eq)
      · rfl
    exact out (scope (h.bound yes))

/-- This is the Presentation consumer of Integration.Records with
the old equality history and the actual batch of the fault. -/
theorem noAvailable (rows : G.Rows N.mem) {A B C : M → Prop}
    (zero : A N.zero) (cover : ∀ x, N.mem x b → B x) :
    ¬ (register N d).Available g A B C := by
  intro avail
  obtain ⟨z,_,chosen,sim⟩ := (register N d).selected avail
  have eq := (LabelHistory.picked N rows d g z).mp chosen.history
  subst z
  have live : T.live (batch N d g y i j) :=
    D.common c hp (batch N d g y i j) (fun t ht => h.picked t (.tail _ ht))
  obtain ⟨q,bounds,rd,bd⟩ := sim N.zero y i j live
  exact h.noInspection ⟨q,fun e => bounds.mp ⟨zero,cover y e⟩,rd,bd⟩

end Fault

/-- A concrete decoder of the trial cannot supply the missing View
for this realization either. -/
theorem Fault.noView (rows : G.Rows N.mem) {p : B.Fm} {θ : Nat → M} {b d y : M}
    {i j : Bool} (h : Fault N d (query N p θ b) b y i j) {k : Nat} {w : R}
    (run : T.realizes (event N d (query N p θ b) y i j) k w) (A : RecordView.Decoder T M) :
    ¬ RecordView.View N A (query N p θ b) (source d (query N p θ b)) y b w := by
  intro view
  apply h.different
  refine RecordView.compare N rows A p θ b (source d (query N p θ b)) y i j w run.1 ?_ ?_ ?_ ?_ view
  · exact h.picked _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact run.2.2 _ (.tail _ (.tail _ (.head _)))
  · exact run.2.2 _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact run.2.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- Two externally supplied tables. Each specification is on the
whole internal rectangle, independently of the chosen conflict. -/
structure Tables (d Q Y t u : M) : Prop where
  old : lt t (pow (num 2) (pair Q (pair (S N.zero) Y))) ∧
    ∀ (g : Query M) (x : M),
      bit t (pair (SourcePA.code id g) (pair N.zero x)) ↔
        lt (SourcePA.code id g) Q ∧ lt x Y ∧ N.mem x (source d g)
  body : lt u (pow (num 2) (pair Q (pair (S N.zero) Y))) ∧
    ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b x : M),
      let g := query N p θ b
      let q := SourcePA.code id g
      bit u (pair q (pair N.zero x)) ↔
        lt q Q ∧ lt x Y ∧ N.diagram.sat g.expr (g.args (N.h N.zero) x)

variable [IsPA M]

theorem tables (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (d Q Y : M) : ∃ t u, Tables N d Q Y t u := by
  obtain ⟨t,ht,old⟩ := LabelHistory.table N a ρ real d Q Y
  obtain ⟨u,hu,body⟩ := LabelMatrices.table N a ρ rows real Q (S N.zero) Y
  refine ⟨t,u,⟨ht,fun g x => ?_⟩,hu,?_⟩
  · exact (old g x).trans (and_congr Iff.rfl (and_congr Iff.rfl
      (N.positive g (source d g) N.zero x)))
  · intro p listed θ b x
    have e := body p listed θ b N.zero x
    exact e.trans (and_congr Iff.rfl ((and_iff_right (lt_succ_self N.zero)).trans
      (and_congr Iff.rfl (RecordCuts.query_iff N rows p θ b (N.h N.zero) x).symm)))

/-- The checked geometric record and original bottom-cell reading
are separate from the packed name test used by the extended reader. -/
structure Origin (ρ : Fin 8 → M) (d k : M) : Prop where
  record : sat (ext d ρ) E.Coded.record
  scope : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope
  read : sat (env ρ d k (num 0) (num 0)) E.Coded.restriction.read
  names : ∀ q, sat (ext (pair d q) (ext q ρ)) (LabelPA.name E.Coded.record)

theorem origin (ρ : Fin 8 → M) (ctx : SatCtx ρ Endpoint.r.selected) :
    ∃ d, Origin ρ d (num 165) := by
  have tr := soundCtx (G.UnitPA.Coded.selected_trial Endpoint.r) ρ ctx
  have scope := LabelRuns.anchor ρ tr (soundCtx LW.baseTime ρ ctx)
  obtain ⟨σ,_,trial,_⟩ := openTrial8 ρ tr
  let d := descriptor (input σ)
  have names (q : M) := (LabelPA.fixed ρ trial q (pair d q)).mpr rfl
  let zero : M := num 0
  let top : Form 4 := .eq (.var 0) (.var 0)
  have atName := LabelPA.atName ρ tr zero (pair d zero) zero (num 165) zero zero
    (names zero) scope top
  have atBottom := LabelPA.unpack ρ zero d zero (num 165) zero zero
    E.Coded.restriction.read top
  exact ⟨d,(E.Coded.PAQuery.fixed ρ trial d).mpr rfl,scope,
    (atBottom.mp (atName.mpr rfl)).1,names⟩

private theorem sameBool {i j : Bool} (h : i = true ↔ j = true) : i = j := by
  cases i <;> cases j
  · rfl
  · cases h.mpr rfl
  · cases h.mp rfl
  · rfl

/-- The disagreement uses the same packed name, slot, time and two
inputs on both sides. Only the additional table parameter changes. -/
theorem opposite (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    {d k Q Y t u : M} (base : Origin ρ d k) (tab : Tables N d Q Y t u)
    (p : B.Fm) (listed : p ∈ rawTableMatrices) (θ : Nat → M) (b y : M)
    {i j : Bool} (h : Fault N d (query N p θ b) b y i j)
    (hq : lt (SourcePA.code id (query N p θ b)) Q) (hy : lt y Y) :
    let g := query N p θ b
    (Seen N ρ d g t k y ↔ i = true) ∧ (Seen N ρ d g u k y ↔ j = true) ∧ t ≠ u := by
  let g := query N p θ b
  let q := SourcePA.code id g
  have atBit (v : M) : Seen N ρ d g v k y ↔ bit v (pair q (pair N.zero y)) :=
    LabelPA.bitAt ρ tr q _ v k N.zero y (base.names q) base.scope
  have first : Seen N ρ d g t k y ↔ i = true := (atBit t).trans
    ((tab.old.2 g y).trans ((and_iff_right hq).trans ((and_iff_right hy).trans h.read)))
  have second : Seen N ρ d g u k y ↔ j = true := (atBit u).trans
    ((tab.body.2 p listed θ b y).trans
      ((and_iff_right hq).trans ((and_iff_right hy).trans h.body)))
  refine ⟨first,second,fun eq => h.different ?_⟩
  have same : i = true ↔ j = true :=
    first.symm.trans ((iff_of_eq (congrArg (fun v => Seen N ρ d g v k y) eq)).trans second)
  exact sameBool same

/-- Fixed matrix, parameters, trial descriptor and disagreeing input
precede the bounds. The read sign is at the packed source itself,
without a change of address depending on Y. -/
theorem negative (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (ctx : SatCtx ρ Endpoint.r.selected)
    (bad : ¬ RawTableSeparation N.mem) :
    ∃ p ∈ rawTableMatrices, ∃ (θ : Nat → M) (b d y : M) (i j : Bool),
      let g := query N p θ b
      Origin ρ d (num 165) ∧ Fault N d g b y i j ∧
        ∀ Q Y, lt (SourcePA.code id g) Q → lt y Y →
          ∃ t u, Tables N d Q Y t u ∧
            (Seen N ρ d g t (num 165) y ↔ i = true) ∧
            (Seen N ρ d g u (num 165) y ↔ j = true) ∧ t ≠ u := by
  have tr := soundCtx (G.UnitPA.Coded.selected_trial Endpoint.r) ρ ctx
  obtain ⟨p,listed,θ,b,fail⟩ := fixed N rows bad
  obtain ⟨d,base⟩ := origin ρ ctx
  obtain ⟨y,i,j,h⟩ := fail d
  refine ⟨p,listed,θ,b,d,y,i,j,base,h,?_⟩
  intro Q Y hq hy
  obtain ⟨t,u,tab⟩ := tables N a ρ rows real d Q Y
  exact ⟨t,u,tab,opposite N ρ tr base tab p listed θ b y h hq hy⟩

#print axioms fixed
#print axioms Fault.late
#print axioms Fault.noAvailable
#print axioms Fault.noView
#print axioms origin
#print axioms opposite
#print axioms negative
end LTF.TOP2.LabelConflict
