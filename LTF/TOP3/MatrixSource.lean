import LTF.TOP3.MatrixRefl
import LTF.TOP3.CommandWire

/-! Read the fixed-register and raw branches separately. The
remaining equality replacement concerns a well-formed antecedent
at the original checked occurrence. -/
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
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' : StateAt L (slots p d) K (S (peak d))}


open LTF.I.References LTF.B.HeadCheck LTF.B.Internal

variable {o q : M} {I : Scale C.series E A (S K)}

section
variable (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
  (hi : le (add R (S (S (peak d)))) H)
  (f : Leaves C.series (slots p d) (atomAt C.series raw U d b) K R d)
  (w : StateAt C.series (slots p d) K (S (peak d)))
include g hi f

theorem literalCases (h : Register.Built o q) (l : lt q d) :
    ¬ Negative B v q w := by
  cases h with
  | k _ _ => exact g.weakenAt hi f w l
  | s _ _ _ => exact g.applyAt hi f w l
  | contra _ _ => exact g.contraAt hi f w l
  | selfInst _ _ => exact g.selfAt hi f w l
  | dist ρ x a b fresh known =>
    let w₁ := val ρ (expr Circuit.regs a)
    let w₂ := val ρ (expr Circuit.regs b)
    exact distAt (i := num x) (a := w₁) (u := w₂) g hi f w l (templateBy (C := C) g hi ρ known x a fresh)

end

def Replacement (q : M) :=
  ∃ x y a u, q = arrow (equal x y) (arrow a u) ∧ WF a ∧ Safe x y a ∧ Subst x y a u

variable (w : StateAt C.series (slots p d) K (S (peak d)))

theorem rawCases (book : Book I U)
    (lines : Lines C.series (edit p d) (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
    (high : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (ok : Cases o q) (l : lt q d) (orig : lt o d) (no : Negative B v q w) :
    Replacement q := by
  have a₀ := book.leaves p d
  cases ok with
  | k _ _ _ _ => exact (lines.weakenAt high a₀ w l no).elim
  | s _ _ _ _ _ _ => exact (lines.applyAt high a₀ w l no).elim
  | contra _ _ _ _ => exact (lines.contraAt high a₀ w l no).elim
  | inst x y a u wf safe sub =>
    have ly : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair _ _)
      (snd_lt_pair _ _)) (snd_lt_pair _ _)) orig
    exact (instAt (C := C) lines high a₀ w l ly wf safe sub no).elim
  | dist x a u wf _ fresh =>
    exact (distAt lines high a₀ w l (fun k =>
      noMentionBy (C := C) lines high x a k wf (Run.quiet fresh)) no).elim
  | refl _ => exact (reflexiveAt book lines high w l no).elim
  | repl x y a u wf safe sub => exact ⟨x,y,a,u,rfl,wf,safe,sub⟩

theorem logicalCases (book : Book I U)
    (lines : Lines C.series (edit p d) (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
    (high : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (small : lt i (num 7)) (hit : Wire.Occurs d q (pair i u))
    (ok : Checked (singleton q (pair i u)) q) (no : Negative B v q w) :
    Replacement q := by
  let r := singleton q (pair i u)
  let ρ : Fin 8 → M := ext q (ext r (fun _ => num 0))
  have pass : sat ρ (LTF.B.prfAt (.var 1) (.var 0)) :=
    (LTF.I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  have l := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  obtain ⟨_,k|k⟩ := Register.source ρ pass q (num 0) i u small rfl
  · have t : lt (pair i u) (one 0 (pair i u)) := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
    have a := lt_trans t (fst_lt_pair _ (num 0))
    have e := lt_trans a (snd_lt_pair q _)
    have r' : lt (pair i u) r := lt_trans (lt_trans e (snd_lt_pair ..)) (fst_lt_pair ..)
    exact rawCases (C := C) w book lines high (splitLogical k) l
      (lt_of_lt_of_le r' (belowHost hit)) no
  exact (literalCases (C := C) lines high (book.leaves p d) w k l no).elim

#print axioms literalCases
#print axioms logicalCases
end LTF.TOP3.Command.Age.Matrix