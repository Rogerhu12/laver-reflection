import LTF.DESCENT.Orbit
import LTF.TOP3.History

/-! Align the actual list and raw labels used by TOP with the
compiled numeral graph. A name outside the domain is never used to
interpret a value in this list. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3
variable {M X : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {w : World M X} {R : TOP3.Reading a ρ w.mem}

def Aligned (w : World M X) (R : TOP3.Reading a ρ w.mem) :=
  ∀ {u x}, R.link u x → w.read u = x

namespace Aligned
variable (link : Aligned w R)
include link

theorem last (k : w.NumberOps) {h n : M} {K : X} (hist : R.History h n K) :
    k.number n = K := by
  let P := fun i => le i n → ∀ u, Gets h i u → w.Digit i u
  have d : Definable P := by
    unfold Definable P le
    apply dp_imp (dp_or (dp_lt (dt_var 0) (dt_const n)) (dp_eq (dt_var 0) (dt_const n)))
    apply dp_all
    apply dp_imp
    · apply app₂ (gets_def h) <;> apply dt_var
    apply app₂ w.digitDef <;> apply dt_var
  have init : P (num 0) := by
    intro _ u hu
    obtain ⟨z,⟨x,hx,hz⟩,empty⟩ := hist.first
    apply k.initial
    rwa [gets_unique hu hx,link hz]
  have step : ∀ i, P i → P (S i) := by
    intro i ih leq v hv
    have hi := lt_of_lt_of_le (lt_succ_self i) leq
    obtain ⟨x,y,⟨b,hb,bx⟩,⟨c,hc,cy⟩,succ⟩ := hist.next i hi
    apply k.advance (ih (le_of_lt hi) b hb)
    rw [gets_unique hv hc,link bx,link cy]
    exact succ
  obtain ⟨u,hu,hk⟩ := hist.last
  exact (k.value (induction_on n d init step (le_refl _) u hu)).trans (link hk)

theorem bandDef {band : X → X → Prop} (b : R.Detect band) :
    Definable₂ (fun x y => band (w.read x) (w.read y)) := by
  obtain ⟨p,dp,g⟩ := b
  let ok := fun v => sat (ext v ρ) a.upper
  have dok : Definable ok := TOP3.Reading.upperDef
  have eq := w.equality
  have eqv (x y : M) : band (w.read x) (w.read y) ↔
      ∃ i j, ok i ∧ ok j ∧ w.read x = w.read i ∧ w.read y = w.read j ∧ p i j := by
    constructor
    · intro hit
      obtain ⟨i,hi⟩ := R.onto (w.read x)
      obtain ⟨j,hj⟩ := R.onto (w.read y)
      exact ⟨i,j,(R.typed i).mpr ⟨_,hi⟩,(R.typed j).mpr ⟨_,hj⟩,
        (link hi).symm,(link hj).symm,(g hi hj).mpr hit⟩
    rintro ⟨i,j,hi,hj,ex,ey,r⟩
    obtain ⟨z,hz⟩ := (R.typed i).mp hi
    obtain ⟨t,ht⟩ := (R.typed j).mp hj
    rw [ex,ey,link hz,link ht]
    exact (g hz ht).mp r
  simp only [Definable₂,eqv]
  apply dp_ex
  apply dp_ex
  apply dp_and (app₁ dok (dt_var _))
  apply dp_and (app₁ dok (dt_var _))
  apply dp_and (app₂ eq (dt_var _) (dt_var _))
  apply dp_and (app₂ eq (dt_var _) (dt_var _))
  apply app₂ dp (dt_var _) (dt_var _)

end Aligned
end LTF.DESCENT
