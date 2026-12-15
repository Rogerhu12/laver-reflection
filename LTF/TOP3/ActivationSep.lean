import LTF.TOP3.ActivationFilter
import LTF.TOP3.SeparationOrigin

/-! The checked separation program now ranges over the whole
hierarchy. The output variable is fixed by the original span. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable {rank : M → M}

open LTF.TOP3.Run (width above)
open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

variable {C : Chain T h H l X}
  (g : Activated P raw rank s) (hi : lt d H) (mark : le (num 2) d)
  (tbl : Good C.series (Env.edit p d) (Env.atom C.series d b raw) v d)
  (f : Logic d (Test.top (Point.frame C.series (Env.slots p d)))
    (CheckAt C.series p v hi) (Env.edit p d).under)
include g tbl mark f

theorem openAll (good : WF c) (low : lt (request c) d) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame C.series (Env.slots p d)))
      (CheckAt C.series p v hi) (num 10) (request c) := by
  have q := (exLow (subLow low)).2
  have hc : lt c d := (conjLow (iffLow (subLow q)).2).2
  have small : le (width c) (output c) :=
    le_trans (le_add_right (width c) (num 2)) (le_add_right (input c) (num 1))
  have same : Unchanged (Test.top (Point.frame C.series (Env.slots p d)))
      ((Env.edit p d).under (output c)) (CheckAt C.series p v hi c) := by
    intro wa wb da ch db yes
    exact Env.checkedOff (p := p) (c := C) (m := raw)
      tbl hi hc good (above good small) da ch db yes
  apply openValid hi f tbl low (indices c) same
  intro w z step a ok lc
  have e := Point.forward step zero_lt_one
  have last := lt_of_le_of_lt (succ_le_of_lt e.sep) (e.dst.bound (zero_le _))
  have dv : Definable (Pos v c) := dpPos (dt_const v) (dt_const c) (dt_var 0)
  have u := Relative.fromColumn (c := C) (Env.liftFinite p d)
    (tbl.rep hi lc) dv (le_of_lt (affordable hi lc)) w
  obtain ⟨y,sel⟩ := g.capture w.front ok w.valid u last (num 0)
  exact ⟨y,Delivered.read g sel ok w.valid hi mark (le_trans (depthLow c) (succ_le_of_lt lc))⟩

theorem allSeparation {o : M} (low : lt q d)
    (ok : Runs (scheme 7 sepA) (pair o q) (num 1)) :
    LTF.TOP3.Command.Valid (Test.top (Point.frame C.series (Env.slots p d)))
      (CheckAt C.series p v hi) (Wire.price q (one 7 o)) q := by
  have cost : le q (Wire.price q (one 7 o)) :=
    le_trans (le_of_lt (lt_trans (fst_lt_pair q (pair (one 0 (one 7 o)) (num 0)))
      (lt_two_pow_self _))) (le_mul_of_pos_right _ (zero_lt_succ _))
  obtain ⟨c,w,rfl⟩ := sepChecked ok
  have base : lt (request c) d →
      LTF.TOP3.Command.Valid (Test.top (Point.frame C.series (Env.slots p d)))
        (CheckAt C.series p v hi) (request c) (request c) := by
    intro l a b step bad
    exact Closes.weaken (openAll (C := C) g hi mark tbl f w l) (quantPrice _ _) step bad
  intro a b step bad
  exact Closes.weaken (f.closeCover _ low base) cost step bad

#print axioms allSeparation
end LTF.TOP3.Command.Heredity
