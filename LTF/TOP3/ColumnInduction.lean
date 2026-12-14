import LTF.TOP3.ColumnAtoms

/-! Structural transport for actual checked codes. The induction
predicate quantifies all active columns and every assignment, and
is definable on the original chain of the trial. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}

open LTF.TOP3.Run (shape renEq renMem renNeg renImp renAll safeNeg safeImp safeAll fixedName)
variable {c : Chain T h H l X}
section
variable {read : M → M → Prop}
variable (g : Command.Good c.series (edit p d) read v d)
  (hd : lt d H) (evidence : ByValue c.series p d v)
include g hd evidence

theorem noMentionBy (x a : M) : lt a d → WF a → Quiet x a →
    Relates c.series (slots p d) v (Off d b x) a a := by
  have r := carryOff p d x
  apply strong_induction_on a (quietDef c p d v x)
  intro z prior h wf q
  cases shape wf with
  | eq i j => exact evidence.eqMatch h h (distinct d b q.eq.1) (distinct d b q.eq.2)
  | mem i j => exact evidence.memMatch h h (distinct d b q.mem.1) (distinct d b q.mem.2)
  | neg u w =>
    have l := Height.negSmall u
    exact Relates.flip g hd r h h (prior _ l (lt_trans l h) w q.neg)
  | imp u t a b =>
    have l := Height.left u t
    have k := Height.right u t
    exact Relates.imply g hd r h h (prior _ l (lt_trans l h) a q.imp.1)
      (prior _ k (lt_trans k h) b q.imp.2)
  | all i u w =>
    by_cases e : i = x
    · subst i
      exact underShadow g hd h
    have l := Height.sub i u
    exact underOff g hd h (prior _ l (lt_trans l h) w (q.all e))

theorem substitutedBy (x y a : M) :
    lt a d → WF a → Safe x y a → ∀ u, replaceAt x y a = u → lt u d →
      Relates c.series (slots p d) v (Rename d b x y) a u := by
  have r := carryRename p d x y
  apply strong_induction_on a (replaceDef c p d v x y)
  intro z prior h wf safe u e k
  cases shape wf with
  | eq i j =>
    rw [renEq] at e
    subst u
    exact evidence.eqMatch h k (replaced d b x y i) (replaced d b x y j)
  | mem i j =>
    rw [renMem] at e
    subst u
    exact evidence.memMatch h k (replaced d b x y i) (replaced d b x y j)
  | neg t w =>
    rw [renNeg] at e
    subst u
    have l := Height.negSmall t
    exact Relates.flip g hd r h k
      (prior _ l (lt_trans l h) w (safeNeg safe) _ rfl (lt_trans (Height.negSmall _) k))
  | imp t z w f =>
    rw [renImp] at e
    subst u
    have l := Height.left t z
    have m := Height.right t z
    exact Relates.imply g hd r h k
      (prior _ l (lt_trans l h) w (safeImp safe).1 _ rfl (lt_trans (Height.left ..) k))
      (prior _ m (lt_trans m h) f (safeImp safe).2 _ rfl (lt_trans (Height.right ..) k))
  | all i t w =>
    rw [renAll] at e
    by_cases n : i = x
    · rw [if_pos n] at e
      subst u
      subst i
      exact (underShadow g hd h).restrict (fun _ _ w => w.1)
    rw [if_neg n] at e
    obtain ⟨ok,fresh⟩ := safeAll safe n
    have l := Height.sub i t
    by_cases a : i = y
    · have f := fresh a
      rw [fixedName x y t w f] at e
      subst u
      have m := noMentionBy g hd evidence x t (lt_trans l h) w f
      exact (underOff g hd h m).restrict (fun _ _ w => w.1)
    subst u
    exact underRename g hd h k n a
      (prior _ l (lt_trans l h) w ok _ rfl (lt_trans (Height.sub ..) k))

end

variable (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
  (hd : lt d H)
include g hd

theorem noMention (x a : M) : lt a d → WF a → Quiet x a →
    Relates c.series (slots p d) v (Off d b x) a a :=
  noMentionBy g hd (byValue g) x a

theorem substituted (x y a : M) :
    lt a d → WF a → Safe x y a → ∀ u, replaceAt x y a = u → lt u d →
      Relates c.series (slots p d) v (Rename d b x y) a u :=
  substitutedBy g hd (byValue g) x y a

#print axioms noMention
#print axioms substituted
end LTF.TOP3.Command.Env
