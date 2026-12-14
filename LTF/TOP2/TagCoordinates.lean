import LTF.G.UnitCells
import LTF.E.CheckedAction
import LTF.E.InternalFields

/-!
# Strict order along two internal coordinate paths

The digit witnesses for the two paths can be different. At each
index strictly below their common length, both adjacent pairs satisfy
the same checked action. Induction is on a definable predicate of
the PA index. No external bound is placed on the length.
-/
namespace LTF.TOP2.TagCoordinates
open Laver.Arith LTF.A.Model
open LTF.E.Coded.PAQuery (Digit Act ActionLaws sat_below sat_adjacent sat_action)
open LTF.G.UnitPA.Coded (orbit coord tests)
open LTF.D.Internal.Supply (slots)
open LTF.D.Internal (Band Window)

variable {M : Type} [Ops M] {n : Nat}

def Orbit (s A P j x y : M) :=
  ∃ t, Digit s t (num 0) x ∧ Digit s t j y ∧
    ∀ i, lt i j → ∃ a b, Digit s t i a ∧ Digit s t (S i) b ∧ Act s A P a b

theorem orbitAt (σ : Fin n → M) (s A P j x y : Term n) :
    sat σ (orbit s A P j x y) ↔
      Orbit (val σ s) (val σ A) (val σ P) (val σ j) (val σ x) (val σ y) := by
  simp only [orbit,tests,List.foldr,sat_ex,sat_and,E.Coded.PAQuery.sat_read,
    sat_below,sat_adjacent,sat_action,val_lift]
  constructor
  · rintro ⟨t,hx,hy,step,_⟩
    exact ⟨t,hx,hy,step⟩
  · rintro ⟨t,hx,hy,step⟩
    exact ⟨t,hx,hy,step,Eq.refl _⟩

variable [IsPA M]

theorem coordAt (σ : Fin n → M) (s A P j c d i : Term n) :
    sat σ (coord s A P j c d i) ↔
      ∃ x y, Gets (val σ c) (val σ i) x ∧ Gets (val σ d) (val σ i) y ∧
        Orbit (val σ s) (val σ A) (val σ P) (val σ j) x y := by
  simp only [coord,tests,List.foldr,sat_ex,sat_and,G.UnitPA.Coded.sat_read,orbitAt,val_lift]
  constructor
  · rintro ⟨x,y,hx,hy,step,_⟩
    exact ⟨x,y,hx,hy,step⟩
  · rintro ⟨x,y,hx,hy,step⟩
    exact ⟨x,y,hx,hy,step,Eq.refl _⟩

omit [IsPA M] in
private theorem digitDef (s t : M) : Definable₂ (Digit s t) := by
  unfold Definable₂ Digit
  definable

theorem ordered {s A P j x y a b : M} (L : ActionLaws s A)
    (bound : lt P (pow (num 2) s)) (left : Orbit s A P j x a)
    (right : Orbit s A P j y b) (gap : lt x y) : lt a b := by
  obtain ⟨t,hx,ha,f⟩ := left
  obtain ⟨u,hy,hb,g⟩ := right
  let H (i : M) := le i j → ∃ v w, Digit s t i v ∧ Digit s u i w ∧ lt v w
  have desc : Definable H := by
    have dt := digitDef s t
    have du := digitDef s u
    unfold Definable H le
    definable
  have base : H (num 0) := fun _ => ⟨x,y,hx,hy,gap⟩
  have step (i : M) (ih : H i) : H (S i) := by
    intro hi
    have small := lt_of_lt_of_le (lt_succ_self i) hi
    obtain ⟨v,w,hv,hw,vw⟩ := ih (le_of_lt small)
    obtain ⟨v',r,hv',hr,fr⟩ := f i small
    obtain ⟨w',q,hw',hq,gq⟩ := g i small
    rw [hv'.unique hv] at fr
    rw [hw'.unique hw] at gq
    obtain ⟨_,low,er⟩ := (L.act_def bound v r).mp fr
    have eq := ((L.act_def bound w q).mp gq).2.2
    have unsat : lt (L.act P v) s := er.symm ▸ low
    have less := L.act_strict unsat vw
    rw [er,eq] at less
    exact ⟨r,q,hr,hq,less⟩
  obtain ⟨v,w,hv,hw,gap'⟩ := induction_on j desc base step (le_refl j)
  rw [hv.unique ha,hw.unique hb] at gap'
  exact gap'

/-- The endpoints are the marker and the last of the six increasing
entries, both read from the left cell in the actual checked trial. -/
theorem leftEnds (σ : Fin 33 → M) (ok : sat σ slots.checked) :
    ∃ x y, Gets (E.Coded.PAQuery.input σ).left (num 0) x ∧
      Gets (E.Coded.PAQuery.input σ).left (num 6) y ∧ lt x y := by
  have res := ((sat_and ..).mp ok).2
  simp only [Window.result,Window.cells,sat_and] at res
  have cell := res.2.1.1
  simp only [Band.cellF,Band.inc,sat_and,sat] at cell
  obtain ⟨_,gap,⟨ab,bc,cd,de,ef⟩,_⟩ := cell
  let l := slots.w.left
  let c : Fin 7 → M := ext (val σ l.p) (ext (val σ l.a) (ext (val σ l.b)
    (ext (val σ l.c) (ext (val σ l.d) (ext (val σ l.e) (fun _ : Fin 1 => val σ l.f))))))
  exact ⟨c 0,c 6,gets_pack c 0,gets_pack c 6,
    lt_trans gap (lt_trans ab (lt_trans bc (lt_trans cd (lt_trans de ef))))⟩

#print axioms orbitAt
#print axioms coordAt
#print axioms ordered
#print axioms leftEnds
end LTF.TOP2.TagCoordinates
