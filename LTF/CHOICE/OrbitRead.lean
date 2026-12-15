import LTF.CHOICE.JumpPrinciple
import LTF.CHOICE.SegmentResult

/-! The intermediate ground segment and the outer Henkin model have
the same arithmetic truth. The extension need only be built over that
segment. Both transfers use the actual translated formula of the proof. -/
namespace LTF.CHOICE
open G A.Model DESCENT Transfer

namespace Orbit
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i : M} (O : Orbit w k d)

theorem layerInf (h : le i d) : ∃ a, InductiveSet (O.rel i) a :=
  O.D.infSegment _ (O.omega h) (O.limit h) (O.stageAt h) (O.large h)

noncomputable def compareLayer (h : le i d) : Comparison w (O.model h) w.mem := by
  have ident : Initial w.mem w.mem id :=
    ⟨fun _ _ t => t,fun _ _ => Iff.rfl,fun _ y _ => ⟨y,rfl⟩⟩
  have eq : Definable₂ (fun i j => id (w.read i) = O.D.read j) := by
    simp only [O.named,id_eq]
    exact w.equality
  exact O.D.compare _ (O.omega h) ident eq (O.stageBound h).closed O.D.base
    ⟨_,O.D.inductiveOmega⟩ (O.layerBase h) (O.layerInf h)

theorem copied (h : le i d) (j : (O.model h).NumberOps) (m : M) :
    k.number m = (j.number m).val :=
  (O.compareLayer h).numberEq k j m

end Orbit

def topIndex {M : Type} [Ops M] (m : M) := S (S (S (S m)))

theorem topHigh {M : Type} [Ops M] [IsPA M] (m : M) :
    lt (S (num 0)) (topIndex m) :=
  lt_succ.mpr (succ_le_of_lt (lt_succ.mpr (zero_le _)))

def Construction : Prop :=
  ∀ (M X : Type) [Ops M] [IsPA M] (w : World M X) (k : w.NumberOps) (m : M)
    (O : Orbit w k (topIndex m)), Realized (O.model (le_refl _)) m

theorem forwardAt (build : Construction) : Tape.Forward := by
  intro M ops pa ρ d g p
  apply Classical.byContradiction
  intro no
  obtain ⟨s,hs,h⟩ := Henkin.reject ρ (Tape.wfPlus ρ d p) no
  let k := numerals (Henkin.base hs) (Henkin.inductiveRow hs)
  obtain ⟨O⟩ := Orbit.existsOf (Henkin.base hs) (Henkin.inductiveRow hs)
    (sourceEmbeds hs k (topIndex d))
  exact h ((O.compareLayer (le_refl _)).transfer g (readback g p (build M _ _ k d O)))

theorem ofConstruction (build : Construction) :
    Laver.Arith.PA (EquivAr prfPlus LaverReflection.prfTE) :=
  Tape.equivAr (forwardAt build)

#print axioms ofConstruction
end LTF.CHOICE
