import LTF.TOP3.MatrixEquality

/-! Pointwise logical rules on the actual finite mixed table. The six
nonreplacement raw tags, and every fixed-register logical leaf, need
no positive time interval. All source tags and their actual checked
occurrences are retained. -/
namespace LTF.RULES.MatrixInstantLogic
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck LTF.B.Internal
open Relative (Scale spanSize)
open Heredity (Rows)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d X K B v i u o q : M}
  {T : Table s t} {P : Slots T h M} {C : Chain T h H l X}
  {raw : M → M → M → Prop} {p : Env.Finite P b}
  {E : Rows P raw} {A : Relative.Look P raw}
  {I : Scale C.series E A (S K)} {U : M → M → Prop}

/-- Preserve the source tag as well as the conclusion in the inversion. -/
private theorem replacementOrigin
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (high : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (ok : Cases o q) (small : lt q d) (source : lt o d)
    (no : Negative B v q w) : ∃ x y a, o = LTF.H.pack 6 [x,y,a] := by
  have leaves := book.leaves p d
  cases ok with
  | k _ _ _ _ => exact (lines.weakenAt high leaves w small no).elim
  | s _ _ _ _ _ _ => exact (lines.applyAt high leaves w small no).elim
  | contra _ _ _ _ => exact (lines.contraAt high leaves w small no).elim
  | inst x y a body formed safe result =>
    have nameSmall : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair _ _)
      (snd_lt_pair _ _)) (snd_lt_pair _ _)) source
    exact (instAt (C := C) lines high leaves w small nameSmall
      formed safe result no).elim
  | dist x a body formed _ fresh =>
    exact (distAt lines high leaves w small (fun k =>
      noMentionBy (C := C) lines high x a k formed (Run.quiet fresh)) no).elim
  | refl _ => exact (reflexiveAt book lines high w small no).elim
  | repl x y a body formed safe result => exact ⟨x,y,a,rfl⟩

theorem noNegative
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (high : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (w : StateAt C.series (Env.slots p d) K (S (peak d)))
    (small : lt i (num 7)) (notSix : i ≠ num 6)
    (hit : Wire.Occurs d q (pair i u))
    (ok : Checked (singleton q (pair i u)) q) : ¬ Negative B v q w := by
  intro no
  let r := singleton q (pair i u)
  let ρ : Fin 8 → M := ext q (ext r (fun _ => num 0))
  have pass : sat ρ (LTF.B.prfAt (.var 1) (.var 0)) :=
    (LTF.I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  have low := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  obtain ⟨_,choice|choice⟩ := Register.source ρ pass q (num 0) i u small rfl
  · have a : lt (pair i u) (one 0 (pair i u)) :=
      lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
    have b := lt_trans a (fst_lt_pair _ (num 0))
    have e := lt_trans b (snd_lt_pair q _)
    have origin : lt (pair i u) r :=
      lt_trans (lt_trans e (snd_lt_pair ..)) (fst_lt_pair ..)
    obtain ⟨x,y,a,six⟩ := replacementOrigin w book lines high
      (splitLogical choice) low (lt_of_lt_of_le origin (belowHost hit)) no
    exact notSix (pair_inj six).1
  exact literalCases (C := C) lines high (book.leaves p d) w choice low no

theorem paidZero
    (book : Book I U)
    (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b)
      K (spanSize (S K)) B v d)
    (high : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (small : lt i (num 7)) (notSix : i ≠ num 6)
    (hit : Wire.Occurs d q (pair i u))
    (ok : Checked (singleton q (pair i u)) q) :
    RateCost C.series p K (S (peak d)) d B v (num 0) q := by
  refine ⟨lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit),?_⟩
  intro w t path no
  exact noNegative book lines high w small notSix hit ok no

#print axioms noNegative
#print axioms paidZero
end LTF.RULES.MatrixInstantLogic
