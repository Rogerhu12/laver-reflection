import LTF.CHOICE.Crown

/-! The initial action fixes the small conditions. Propagate its
alignment by induction in the original arithmetic model. -/
namespace LTF.CHOICE.Orbit
open G A.Model DESCENT Syntax Lift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {m : M} (O : Orbit w k (topIndex m)) {s : O.Layer (topIndex m)}
  (U : Build (O.rel (topIndex m)) s O.summit)
  {A : Recipe} (h : A.Log (O.rel (topIndex m)) s O.summit)
  (J : O.Shift) (v : U.Valid (O.layerBase (le_refl _)))
include v

theorem firstMaster : (O.stretch U h J _ (zero_le (S m))).Master := by
  have l := zero_le (S m)
  let a := O.siteAt U (lower l)
  let b := O.siteAt U (higher l)
  have E := O.actsAt U h J l
  obtain ⟨q⟩ := U.inhabited b
  have fixed := J.fixed U (a := a) (b := b) v rfl (O.siteDirect U h (lower l)) E
  exact ⟨q,U.F.masterStart U.limits (a := a) (b := b) (φ := E.image)
    (O.sitesRise U l) fixed q⟩

theorem nextMaster (i : M) (l : le i m)
    (e : (O.stretch U h J i (le_of_lt (lt_succ.mpr l))).Master) :
    (O.stretch U h J (S i) (succ_le_of_lt (lt_succ.mpr l))).Master := by
  have j := le_of_lt (lt_succ.mpr l)
  have j' := succ_le_of_lt (lt_succ.mpr l)
  let a := O.siteAt U (lower j)
  let b := O.siteAt U (higher j)
  let c := O.siteAt U (higher j')
  have E := O.actsAt U h J j'
  obtain ⟨p,align⟩ := e
  obtain ⟨q,_,hq⟩ := U.F.masterStep U.limits (O.layerBase (le_refl _)) v.masterData
    (a := a) (b := b) (c := c) (φ := (O.actsAt U h J j).image)
    (O.sitesRise U j) (O.sitesRise U j')
    (O.siteDirect U h (higher j)) (O.siteDirect U h (higher j'))
    E (J.actionGraph E) (J.step (lower j)) (p := p) align (fun _ => rfl)
  exact ⟨q,hq⟩

theorem lastMaster : (O.stretch U h J (S m) (le_refl _)).Master :=
  O.masters (m := m) (f := U.f) (O.stretch U h J)
    (O.firstMaster U h J v) (O.nextMaster U h J v)

#print axioms lastMaster
end LTF.CHOICE.Orbit
