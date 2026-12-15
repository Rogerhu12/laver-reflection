import LTF.GROWTH.Small.Map

/-! The table is always obtained from the particular certificate.
All indices here, including the varying row index, can be internal. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked

noncomputable def cut (r x : M) := Classical.choose (remainder (two_pow_pos r) x)

theorem remCut (r x : M) : Rem (pow (num 2) r) x (cut r x) :=
  Classical.choose_spec (remainder (two_pow_pos r) x)

theorem cutIff : cut r x = y ↔ Rem (pow (num 2) r) x y :=
  ⟨fun e => e ▸ remCut r x,fun h => (remCut ..).unique h⟩

theorem valIff : val2 r x = y ↔
    le y r ∧ ∀ i, le i r → (le i y ↔ PowDiv i x) := by
  refine ⟨fun e => e ▸ ⟨val2_bound r x,fun _ h => val2_spec h x⟩,?_⟩
  rintro ⟨h,g⟩
  exact le_antisymm ((g _ (val2_bound ..)).mpr ((val2_spec (val2_bound ..) x).mp (le_refl _)))
    ((val2_spec h x).mpr ((g y h).mp (le_refl _)))

variable {N : Nat} {f g : (Fin N → M) → M}

theorem mapCut (a : Map f) (b : Map g) : Map (fun e => cut (f e) (g e)) := by
  apply Map.ap (F := cut) _ a b
  intro r i j k
  simp only [cutIff,Rem]
  definable

theorem mapVal (a : Map f) (b : Map g) : Map (fun e => val2 (f e) (g e)) := by
  apply Map.ap (F := val2) _ a b
  intro r i j k
  simp only [valIff,le,PowDiv]
  definable

variable (C : Spec s c)

theorem opIff (x y z : M) :
    C.op x y = z ↔ ∃ a b, Rem (pow (num 2) s) x a ∧ Rem (pow (num 2) s) y b ∧
      LTF.E.Coded.PAQuery.Entry s c a b z := by
  constructor
  · rintro rfl
    exact ⟨_,_,C.rem x,C.rem y,(C.lookup_op x y).2⟩
  rintro ⟨a,b,h,g,p⟩
  rw [h.unique (C.rem x),g.unique (C.rem y)] at p
  exact Digit.unique (C.lookup_op x y).2 p

theorem mapStar (a : Map f) (b : Map g) : Map (fun e => C.table.star (f e) (g e)) := by
  apply Map.ap (F := C.op) _ a b
  intro r i j k
  simp only [opIff,Rem,LTF.E.Coded.PAQuery.Entry,Digit,S]
  definable

theorem mapAct (a : Map f) (b : Map g) : Map (fun e => C.table.action (f e) (g e)) :=
  mapVal (mapConst s) (mapStar C a (mapPow (mapConst (num 2)) b))

#print axioms mapStar
#print axioms mapAct
end LTF.GROWTH.Small
