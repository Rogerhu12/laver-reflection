import LTF.TOP3.MatrixAlpha

/-! Capture and shadowing follow the two raw programs. When the
new name is bound, the fixed-name theorem removes the substitution
before the comparison is made. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {z r : M}


open LTF.TOP3.Run (shape renEq renMem renNeg renImp renAll safeNeg safeImp safeAll fixedName)

private theorem quietDef (c : Chain T h H l X) (p : Env.Finite P b) (d K R B v x : M) :
    Definable (fun a => lt a d → WF a → Quiet x a →
      Corresponds c.series (slots p d) K R B v (Off d b x) a a) := by
  unfold Definable
  repeat' first
    | apply app₂ (correspondsDef c (Env.liftFinite p d) K R B v (Env.offDef d b x))
    | apply LTF.TOP3.Run.dpWf
    | apply LTF.TOP3.Run.dpQuiet
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

private theorem replaceDef (c : Chain T h H l X) (p : Env.Finite P b) (d K R B v x y : M) :
    Definable (fun a => lt a d → WF a → Safe x y a → ∀ u, replaceAt x y a = u → lt u d →
      Corresponds c.series (slots p d) K R B v (Rename d b x y) a u) := by
  unfold Definable
  repeat' first
    | apply app₂ (correspondsDef c (Env.liftFinite p d) K R B v (Env.renameDef d b x y))
    | apply LTF.TOP3.Run.dpWf
    | apply LTF.TOP3.Run.dpSafe
    | apply LTF.TOP3.Run.dpReplace
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

variable (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
  (hi : le (add R (S (S (Syntax.peak d)))) H)
include g hi

theorem noMentionBy (x a : M) : lt a d → WF a → Quiet x a →
    Corresponds C.series (slots p d) K R B v (Off d b x) a a := by
  have r := Env.carryOff p d x
  apply strong_induction_on a (quietDef C p d K R B v x)
  intro z prior h wf q
  cases shape wf with
  | eq i j => exact twinEqual g hi h h r (Env.distinct d b q.eq.1) (Env.distinct d b q.eq.2)
  | mem i j => exact twinMember g hi h h r (Env.distinct d b q.mem.1) (Env.distinct d b q.mem.2)
  | neg u w =>
    have l := Height.negSmall u
    exact pairFlip g h h (prior _ l (lt_trans l h) w q.neg)
  | imp u t a b =>
    have l := Height.left u t
    have k := Height.right u t
    exact twinArrow g hi h h (prior _ l (lt_trans l h) a q.imp.1)
      (prior _ k (lt_trans k h) b q.imp.2)
  | all i u w =>
    by_cases e : i = x
    · subst i
      exact twinShadow g hi h
    have l := Height.sub i u
    exact twinOff g hi h (prior _ l (lt_trans l h) w (q.all e))

theorem substitutedBy (x y a : M) :
    lt a d → WF a → Safe x y a → ∀ u, replaceAt x y a = u → lt u d →
      Corresponds C.series (slots p d) K R B v (Rename d b x y) a u := by
  have r := Env.carryRename p d x y
  apply strong_induction_on a (replaceDef C p d K R B v x y)
  intro z prior h wf safe u e k
  cases shape wf with
  | eq i j =>
    rw [renEq] at e
    subst u
    exact twinEqual g hi h k r (Env.replaced d b x y i) (Env.replaced d b x y j)
  | mem i j =>
    rw [renMem] at e
    subst u
    exact twinMember g hi h k r (Env.replaced d b x y i) (Env.replaced d b x y j)
  | neg t w =>
    rw [renNeg] at e
    subst u
    have l := Height.negSmall t
    exact pairFlip g h k
      (prior _ l (lt_trans l h) w (safeNeg safe) _ rfl (lt_trans (Height.negSmall _) k))
  | imp t z w f =>
    rw [renImp] at e
    subst u
    have l := Height.left t z
    have m := Height.right t z
    exact twinArrow g hi h k
      (prior _ l (lt_trans l h) w (safeImp safe).1 _ rfl (lt_trans (Height.left ..) k))
      (prior _ m (lt_trans m h) f (safeImp safe).2 _ rfl (lt_trans (Height.right ..) k))
  | all i t w =>
    rw [renAll] at e
    by_cases n : i = x
    · rw [if_pos n] at e
      subst u
      subst i
      exact (twinShadow g hi h).restrict (Y := Rename d b x y) (fun _ _ w => w.1)
    rw [if_neg n] at e
    obtain ⟨ok,fresh⟩ := safeAll safe n
    have l := Height.sub i t
    by_cases a : i = y
    · have f := fresh a
      rw [fixedName x y t w f] at e
      subst u
      have m := noMentionBy (C := C) g hi x t (lt_trans l h) w f
      exact (twinOff g hi h m).restrict (Y := Rename d b x y) (fun _ _ w => w.1)
    subst u
    exact twinRename g hi h k n a
      (prior _ l (lt_trans l h) w ok _ rfl (lt_trans (Height.sub ..) k))

#print axioms noMentionBy
#print axioms substitutedBy
end LTF.TOP3.Command.Age.Matrix
