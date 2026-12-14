import LTF.TOP3.RelativeSigns
import LTF.TOP3.ColumnCompile
import LTF.TOP3.CommandPaid

/-! Pay the actual price of a logical origin in a relative table.
The two binder cases use different evidence. Raw formulas use their
variable check. Register expressions use the original checked ticket. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Down lowEq lowMem eqRead memRead)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {raw : M → M → M → Prop}
namespace Binary
open LTF.I.References LTF.B.HeadCheck LTF.B.Internal
variable {c : Chain T h H l X} {o q r : M}

private theorem small (q o : M) : le (num 5) (Wire.price q o) :=
  le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 2^5))) (Wire.baseRoom q o)

private theorem lowOrigin (hit : Wire.Occurs d q o) : lt o d := by
  have a : lt o (one 0 o) := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have b := lt_trans a (fst_lt_pair _ (num 0))
  have k := lt_trans b (snd_lt_pair q _)
  exact lt_of_lt_of_le (lt_trans (lt_trans k (snd_lt_pair ..)) (fst_lt_pair ..)) (belowHost hit)

variable (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
  (hd : lt d H)
  (f : Logic d (Test.top (Point.frame c.series (slots p d)))
    (tests c.series (slots p d) v hd) (edit p d).under)
include g hd f

theorem compiled (ok : Register.Built o q) (bound : lt q d) :
    Command.Valid (Test.top (Point.frame c.series (slots p d))) (tests c.series (slots p d) v hd)
      (num 5) q := by
  cases ok with
  | k _ _ => exact f.weak bound
  | s _ _ _ => exact f.applyRule bound
  | contra _ _ => exact f.classical bound
  | selfInst _ _ => exact f.selfInst bound
  | dist ρ x a b fresh known =>
    let m := val ρ (expr Circuit.regs a)
    let r := val ρ (expr Circuit.regs b)
    let u := arrow (quant (num x) (arrow m r)) (arrow m (quant (num x) r))
    change lt u d at bound
    have l := argL (argR bound)
    have z := templateBy g hd (lookup g) ρ known x a fresh l
    intro w t path bad
    exact f.dist (x := num x) (a := m) (b := r) bound (positiveOffBy g hd l z) path bad

variable (R : Rows P raw) (down : Down P raw) (hi : lt (S (num 0)) H)
include R down hi

theorem direct (ok : Cases o q) (bound : lt q d) (origin : lt o d) :
    Command.Valid (Test.top (Point.frame c.series (slots p d))) (tests c.series (slots p d) v hd)
      (Wire.price q o) q := by
  have price := small q o
  intro w t path bad
  cases ok with
  | k _ _ _ _ => exact Closes.weaken (f.weak bound) price path bad
  | s _ _ _ _ _ _ => exact Closes.weaken (f.applyRule bound) price path bad
  | contra _ _ _ _ => exact Closes.weaken (f.classical bound) price path bad
  | inst x y a u wf safe sub =>
    have ly : lt y d := lt_trans (lt_trans (lt_trans (fst_lt_pair _ _)
      (snd_lt_pair _ _)) (snd_lt_pair _ _)) origin
    have neg := negativeAt g hd (lookup g) (subLow (argL bound)) (argR bound) wf safe sub
    exact Closes.weaken (instanceLine f bound ly neg)
      (le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 5))) price) path bad
  | dist x a _ wf _ fresh =>
    have l := argL (argR bound)
    have z := noMentionBy g hd (lookup g) x a l wf (Run.quiet fresh)
    exact Closes.weaken (f.dist bound (positiveOffBy g hd l z)) price path bad
  | refl _ => exact Closes.weaken (f.reflexive bound) price path bad
  | repl _ _ _ _ wf safe sub =>
    exact paid g hd R down hi f _ bound wf safe sub path bad

theorem logical (tag : lt i (num 7)) (hit : Wire.Occurs d q (pair i r))
    (ok : Checked (singleton q (pair i r)) q) :
    Command.Valid (Test.top (Point.frame c.series (slots p d))) (tests c.series (slots p d) v hd)
      (Wire.price q (pair i r)) q := by
  let line := singleton q (pair i r)
  let ρ : Fin 8 → M := ext q (ext line (fun _ => num 0))
  have pass : sat ρ (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  have l := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  intro w t path bad
  obtain ⟨_,k|k⟩ := Register.source ρ pass q (num 0) i r tag rfl
  · exact direct g hd f R down hi (splitLogical k) l (lowOrigin hit) path bad
  exact Closes.weaken (compiled g hd f k l) (small _ _) path bad

#print axioms compiled
#print axioms direct
#print axioms logical
end Binary
end LTF.TOP3.Command.Env
