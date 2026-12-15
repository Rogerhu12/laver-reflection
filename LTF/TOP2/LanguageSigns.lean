import LTF.TOP2.RecordCuts
import LTF.TOP2.InterfaceQuotient

/-!
# The eleven closed separation instances at a common finite stage

Their conjunction is a single Raw formula with the designated zero
as its only parameter. A scheduled decision for this one formula
persists on every later realization. Coherence on the same edge
excludes the opposite sign even when other finite tests are partial.
-/
namespace LTF.TOP2.RecordSigns
open LTF.F.Signs
open LTF.E.FGConsumer (Names)
open LTF.B.Fm (Holds)
open Interface (RawTableSeparation rawTableMatrices)

variable {V R : Type} {T : F.Trials R} {p : F.Cond}
variable {D : T.Tasks} {hp : T.live p} (N : Names D hp V)

/-- An explicit sentence for each list of matrices. The conjunction is
formed after closing each instance, so parameter names may be reused. -/
def sentence : List B.Fm → B.Fm
  | [] => .all 0 (.eq 0 0)
  | q :: qs => B.ZFHelpers.andF (B.ZAx.sep q).form (sentence qs)

private theorem valid_iff {r : V → V → Prop} {θ : Nat → V} (a : B.ZAx) :
    Holds r θ a.form ↔ B.Valid r a.form := by
  refine ⟨fun h η => (B.Fm.holds_congr a.form (s := θ) (t := η) ?_).mp h,fun h => h θ⟩
  intro i hi
  rw [B.ZAx.closed] at hi
  contradiction

private theorem valid_cons (P : B.Fm → Prop) (q : B.Fm) (qs : List B.Fm) :
    (P q ∧ ∀ a ∈ qs, P a) ↔ ∀ a ∈ q :: qs, P a := by
  constructor
  · rintro ⟨head,tail⟩ a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact head
    · exact tail a ha
  · exact fun h => ⟨h q (.head _),fun a ha => h a (.tail _ ha)⟩

theorem holds_sentence {r : V → V → Prop} {θ : Nat → V} (qs : List B.Fm) :
    Holds r θ (sentence qs) ↔ ∀ q ∈ qs, B.Valid r (B.ZAx.sep q).form := by
  induction qs with
  | nil =>
    constructor
    · intro h q hq
      cases hq
    · exact fun _ _ => rfl
  | cons q qs ih =>
    rw [sentence,B.holds_andF,valid_iff (.sep q),ih]
    exact valid_cons (fun a => B.Valid r (B.ZAx.sep a).form) q qs

/-- The schedule needs to decide only this one open Raw formula.
Its sole free name carries the designated zero of the record reading. -/
def test : Raw 1 :=
  RecordCuts.compile N (sentence rawTableMatrices) 0 (fun _ => 0)

def tag (b : Bool) := N.tag (test N) (fun _ => N.zero) b

theorem selected (rows : G.Rows N.mem) :
    N.diagram.sat (test N) (fun _ => N.zero) ↔ RawTableSeparation N.mem :=
  (RecordCuts.correct N rows (sentence rawTableMatrices) (0 : Fin 1)
    (fun _ => 0) (fun _ => N.zero) rfl).trans (holds_sentence rawTableMatrices)

/-- The chosen sign is realized in every sufficiently late trial.
A finite test of the opposite sign, even if unselected, would violate
coherence at that same edge. -/
theorem settles {m : Nat} (f : Raw m) (ρ : Fin m → V) :
    ∃ k, ∀ j, k ≤ j → ∀ w, D.run p hp j w → ∀ e,
      T.holds w (N.tag f ρ e) ↔ N.diagram.mark f ρ e := by
  obtain ⟨s,hs⟩ : ∃ s, N.diagram.mark f ρ s :=
    (N.diagram.total f ρ).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨k,hk⟩ := (N.correct f ρ s).mpr hs
  refine ⟨k,?_⟩
  intro j le w hw e
  have fixed : T.holds w (N.tag f ρ s) := hw.2.2 _ (D.mono p hp le hk)
  constructor
  · intro hit
    have a := N.schedule.carry w hw.1 ⟨m,f,ρ,s⟩ fixed
    have b := N.schedule.carry w hw.1 ⟨m,f,ρ,e⟩ hit
    have eq : s = e := (N.schedule.edge w).coherent a.1 b.1
    exact eq ▸ hs
  · intro other
    have eq : s = e := by
      cases s <;> cases e
      · rfl
      · exact (N.diagram.clash (N.diagram.oppose other) hs).elim
      · exact (N.diagram.clash (N.diagram.oppose hs) other).elim
      · rfl
    exact eq ▸ fixed

/-- One late finite realization reads the status of every closed
instance. No further request is made as the width or parameters vary. -/
theorem common (rows : G.Rows N.mem) :
    ∃ k, ∀ j, k ≤ j → ∀ w, D.run p hp j w →
      (T.holds w (tag N true) ↔ RawTableSeparation N.mem) ∧
      (T.holds w (tag N false) ↔ ¬ RawTableSeparation N.mem) := by
  obtain ⟨k,late⟩ := settles N (test N) (fun _ => N.zero)
  refine ⟨k,?_⟩
  intro j le w run
  have signs := late j le w run
  have yes := selected N rows
  refine ⟨(signs true).trans yes,(signs false).trans (Iff.trans ?_ (not_congr yes))⟩
  exact ⟨fun hn h => N.diagram.clash (N.diagram.oppose h) hn,
    (N.diagram.total _ _).resolve_left⟩

/-- It suffices to exclude the negative sign at one length cutoff
among realizations of the original finite condition p. -/
theorem ofCutoff (rows : G.Rows N.mem)
    (cut : ∃ k, ∀ w, T.realizes p k w → ¬ T.holds w (tag N false)) :
    RawTableSeparation N.mem := by
  obtain ⟨k,no⟩ := cut
  obtain ⟨i,late⟩ := common N rows
  let j := max i k
  obtain ⟨w,hw⟩ := D.many p hp j
  have hk : T.realizes p k w := by
    have start : (D.stage p hp 0).val = p := D.unique (D.graph p hp 0) .start
    refine ⟨hw.1,Nat.le_trans (Nat.succ_le_succ (Nat.le_max_right i k)) hw.2.1,?_⟩
    intro u hu
    apply hw.2.2 u
    apply D.mono p hp (Nat.zero_le j)
    rwa [start]
  exact Classical.byContradiction fun bad =>
    no w hk ((late j (Nat.le_max_left _ _) w hw).2.mpr bad)

#print axioms selected
#print axioms common
#print axioms ofCutoff
end LTF.TOP2.RecordSigns
