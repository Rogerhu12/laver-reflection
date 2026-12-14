import LTF.TOP3.ExpiryRange

/-! The original two quantified variable numbers are 0 and 1.
The support for storing the collection uses the last coordinate,
whereas the individual values need only the first coordinate. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family slice)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop}
variable {H l X n a r R f e m c : M} {F G : M → M}
variable {B : Prefix (Env.slots p d) r}

variable (g : Graded P raw rank s)

theorem twoSteps (f : Front s h H F) (l : le (num 2) H) :
    le (S (S (F (num 0)))) (F H) := by
  have z := zero_lt_one (M := M)
  have w : lt (num 1) (num 2 : M) := by
    rw [numeral 1]
    exact lt_succ_self _
  have u := f.inc z (le_trans (le_of_lt w) l)
  exact succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt u) (f.inc (lt_of_lt_of_le w l)
    (le_refl _)))

include g

theorem imageAt (f : Front s h H F) (l : le (num 2) H)
    (endAt : lt (S (F H)) s) (o : (slots g p).ok (F (num 0)) a)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    {A : Prefix (Env.slots (finite g p) d) r}
    (rows : Family (Env.slots (finite g p) d) (F H) (slice A F H)) :
    ∃ y, Represents g p (F H) (outputs (finite g p) raw A F H a e) y := by
  have b := outputsFamily (restrictedRows g p) (restrictedLocal g p) f o old rows
  exact collectLow g b (twoSteps f l)
    (le_trans f.start (f.mono (zero_le _) (le_refl _))) endAt
    (fun _ _ t => outputsLow t)

theorem tapeImage {C : Chain T h H l X} {atom : M → M → Prop}
    (w : Point C.series (Env.slots (finite g p) d))
    (o : (slots g p).ok (w.col (num 0)) a)
    (endAt : lt (S (w.col H)) s)
    (t : Good C.series (Env.edit (finite g p) d) atom v d)
    (hi : lt d H) (l : le (num 2) d) (c : M) (hc : lt c d) :
    ∃ y, Represents g p (w.col H)
      (outputs (finite g p) raw
        (hull C.series (Env.slots (finite g p) d) (le_of_lt (affordable hi hc)) (Pos v c))
        w.col H a w.arg) y := by
  have dv : Definable (Pos v c) := dpPos (dt_const v) (dt_const c) (dt_var 0)
  have u := Relative.fromColumn (c := C) (Env.liftFinite (finite g p) d)
    (t.rep hi hc) dv (le_of_lt (affordable hi hc)) w
  exact imageAt g w.front (le_trans l (le_of_lt hi)) endAt o w.valid u

#print axioms tapeImage
end LTF.TOP3.Command.Heredity.Expiry
