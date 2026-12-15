import LTF.CHOICE.MoveOrder
import LTF.CHOICE.TapeConstruct

/-! Specialize the iteration to the critical sequence. The last
stage is the third successor after the requested proof length. -/
namespace LTF.CHOICE.Orbit
open G A.Model DESCENT Syntax Lift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {m i : M} (O : Orbit w k (topIndex m)) {s : O.Layer (topIndex m)}
  (U : Build (O.rel (topIndex m)) s O.summit)

noncomputable def siteAt (l : lt i (S (S (S m)))) : Sites (O.rel (topIndex m)) U.D.tail :=
  ⟨O.levelIn (lt_trans l (lt_succ_self _)) (le_refl _),by
    rw [U.tail]
    exact O.ascending l (le_of_lt (lt_succ_self _))⟩

theorem higher (l : le i (S m)) : lt (S i) (S (S (S m))) :=
  lt_succ.mpr (succ_le_of_lt (lt_succ.mpr l))

theorem lower (l : le i (S m)) : lt i (S (S (S m))) :=
  lt_trans (lt_succ_self _) (higher l)

theorem sitesRise (l : le i (S m)) :
    O.rel (topIndex m) (O.siteAt U (lower l)).val (O.siteAt U (higher l)).val :=
  O.grows (lt_trans (lower l) (lt_succ_self _))

variable {A : Recipe} (h : A.Log (O.rel (topIndex m)) s O.summit)
include h in
theorem siteDirect (l : lt i (S (S (S m)))) :
    O.rel (topIndex m) (O.siteAt U l).val U.D.direct :=
  O.direct U h (lt_trans l (lt_succ_self _)) (Or.inl (U.site (O.siteAt U l)))

include h in
theorem summitDirect : O.rel (topIndex m) O.summit U.D.direct :=
  O.direct U h (lt_succ_self (S (S (S m)))) (Or.inr rfl)

variable (J : O.Shift)
include h in
theorem actsAt (l : le i (S m)) :
    J.Acts (U.F.side (O.siteAt U (lower l))) (U.F.side (O.siteAt U (higher l)))
      (O.siteAt U (lower l)).val (O.siteAt U (higher l)).val :=
  J.action U (a := O.siteAt U (lower l)) (b := O.siteAt U (higher l)) h (J.step (lower l))

noncomputable def stretch (h : A.Log (O.rel (topIndex m)) s O.summit)
    (J : O.Shift) (i : M) (l : le i (S m)) : O.Interval U.f i where
  low := lt_trans (higher l) (lt_succ_self _)
  P := U.F.side (O.siteAt U (lower l))
  Q := U.F.side (O.siteAt U (higher l))
  cut := U.F.between U.limits (a := O.siteAt U (lower l))
    (b := O.siteAt U (higher l)) (O.sitesRise U l)
  image := (O.actsAt U h J l).image
  first := U.F.reports (O.siteAt U (lower l))
  second := U.F.reports (O.siteAt U (higher l))
  trim := U.F.trimBetween U.limits (a := O.siteAt U (lower l))
    (b := O.siteAt U (higher l)) (O.sitesRise U l)
  act := J.onCondition (O.actsAt U h J l)

#print axioms stretch
end LTF.CHOICE.Orbit
