import LTF.GROWTH.Small.Cut

/-! Evaluation at a smaller level. The operation and the action are
always those of the one original certificate. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked

noncomputable abbrev J (C : Spec s c) := C.table.action

theorem earlier (C : Spec s c) (h : lt (J C a n) s) (b : le i n) : lt (J C a i) s :=
  lt_of_le_of_lt (C.table.act_mono b) h

noncomputable def ev (C : Spec s c) (r a x : M) := cut r (C.table.star a x)

theorem mapEv (C : Spec s c) {N : Nat} {f g h : (Fin N → M) → M}
    (u : Map f) (v : Map g) (w : Map h) :
    Map (fun e => ev C (f e) (g e) (h e)) :=
  mapCut u (mapStar C v w)

theorem mapPowDiv {N : Nat} {f g : (Fin N → M) → M}
    (u : Map f) (v : Map g) : DP (fun e => PowDiv (f e) (g e)) := by
  simp only [← cutZero]
  exact mapEq (mapCut u v) (mapConst _)

macro "small_def" : tactic =>
  `(tactic| (try unfold LTF.A.Model.Definable) <;> (try unfold LTF.A.Model.Definable₂)
    <;> repeat' first
      | apply dp_and
      | apply dp_or
      | apply dp_iff
      | apply dp_not
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
      | apply mapEq
      | apply mapLt
      | apply mapLe
      | apply mapPowDiv
      | apply mapVar
      | apply mapConst
      | apply mapAdd
      | apply mapMul
      | apply mapPow
      | apply mapS
      | apply mapEv
      | apply mapCut
      | apply mapVal
      | apply mapAct
      | apply mapStar
      | (apply mapOne; case G => assumption))

theorem definableEv (C : Spec s c) (r a : M) :
    Definable₂ (fun x y => ev C r a x = y) := by
  small_def

theorem definableAct (C : Spec s c) (a : M) :
    Definable₂ (fun x y => J C a x = y) := by
  small_def

theorem definableJRow (C : Spec s c) (x : M) :
    Definable₂ (fun a y => J C a x = y) := by
  small_def

#print axioms definableJRow
end LTF.GROWTH.Small
