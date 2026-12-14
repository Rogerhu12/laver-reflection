import LTF.TOP3.Singleton
import LTF.A.HoldsCollection

/-! T3-R. A host test with the prescribed trial count. Neither a
valuation nor an arbitrary initial segment is an external parameter.
The induction below keeps the suffix and clipped-segment priors. -/
namespace LTF.TOP3.High
open LTF.F.Internal
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.H6

variable {M : Type} [Ops M] [IsPA M]

/-- Slots of τ are the actual proof tape, assignment and block.
The one existential trial must pass every test of the original batch. -/
def Host (τ : Fin 3 → M) :=
  sat τ I.datum.accepted ∧
    ∃ u, sat (ext u (ext (val τ Time.count) τ)) r.plan.schedule.batch.cover

theorem host_iff (τ : Fin 3 → M) : Host τ ↔
    ∃ i u z, SatCtx (ext z (ext u (ext i τ))) (Time.localCtx r.plan) := by
  constructor
  · rintro ⟨accepted,u,c⟩
    let i := val τ Time.count
    have final : sat (ext u (ext i τ)) (I.datum.finalAt (Time.diagram r.plan)) := by
      rw [F.Internal.Triple.finalAt,sat_and,sat_lift]
      exact ⟨rfl,c⟩
    have emp : SatCtx τ [] := fun _ h => (List.not_mem_nil h).elim
    obtain ⟨z,d⟩ := (sat_ex ..).mp (soundCtx (Time.readList r.plan) τ emp i u final)
    refine ⟨i,u,z,?_⟩
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · rw [sat_lift,sat_lift,sat_lift]
          exact accepted
      · rw [sat_lift]
        exact final
    · exact d
  · rintro ⟨i,u,z,s⟩
    have final := soundCtx (Time.finalAt r.plan) _ s
    rw [sat_lift,F.Internal.Triple.finalAt,sat_and,sat_lift] at final
    have accepted : sat (ext z (ext u (ext i τ))) I.datum.accepted.lift.lift.lift :=
      s _ (.tail _ (.tail _ (.head _)))
    rw [sat_lift,sat_lift,sat_lift] at accepted
    have hi : i = val τ Time.count := final.1
    refine ⟨accepted,u,?_⟩
    rw [← hi]
    exact final.2

theorem hostOfCtx (ρ : Fin 6 → M) (t : M) (ctx : SatCtx (ext t ρ) Pieces.ctx) :
    ∃ τ : Fin 3 → M, τ 0 = ρ 3 ∧ Host τ := by
  let τ : Fin 3 → M := fun i => ρ i.succ.succ.succ
  refine ⟨τ,rfl,(host_iff _).mpr ⟨ρ 2,ρ 1,ρ 0,?_⟩⟩
  have split : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) τ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  have loc : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  rw [← split]
  exact loc

abbrev SoundStep (ρ : Fin 6 → M) (t : M) :=
  sat (ext t ρ) (segmentValid truth)

/-- Any uniform step for a smaller segment in the same host yields the
actual prior at the given bound. No standardness of the bound is used. -/
theorem runPrior (ρ : Fin 6 → M) (bound : M) (loc : SatCtx ρ (Time.localCtx r.plan))
    (step : ∀ t, lt t bound → SatCtx (ext t ρ) Pieces.ctx → SoundStep ρ t) :
    SatCtx (ext bound ρ) Pieces.ctx := by
  let P := fun n => le n bound → sat (ext n ρ) (Code.below (segmentValid truth))
  have d : Definable P := by
    unfold P Definable
    apply dp_imp
    · unfold le
      definable
    · apply Cutoff.dp_sat
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact dt_var 0
      · exact dt_const (ρ j)
  have make (n : M) (below : sat (ext n ρ) (Code.below (segmentValid truth))) :
      SatCtx (ext n ρ) Pieces.ctx := by
    have old : sat (ext n ρ) (Code.below (I.Lines.valid truth)) := by
      apply (I.Lines.below_iff ..).mpr
      intro u hu
      exact Pieces.suffix ρ u ((I.Lines.below_iff ..).mp below u hu)
    exact (((raise_iff n).mpr loc).cons old).cons below
  have reach : P bound := by
    apply induction_on bound d
    · exact fun _ => (I.Lines.below_iff ..).mpr (fun _ h => (not_lt_zero _ h).elim)
    intro n ih ns
    have small := lt_of_lt_of_le (lt_succ_self n) ns
    have old := ih (le_of_lt small)
    apply (I.Lines.below_iff ..).mpr
    intro u hu
    rcases lt_succ.mp hu with h | e
    · exact (I.Lines.below_iff ..).mp old u h
    · subst u
      exact step n small (make n old)
  exact make bound (reach (le_refl bound))

#print axioms host_iff
#print axioms runPrior
end LTF.TOP3.High
