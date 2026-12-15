import LTF.HUGE.Set.Replacement
import LTF.HUGE.Set.Targets
import LTF.CHOICE.TapeCollection
import LTF.CHOICE.TapeRank

/-! The seven fixed axioms and the actual scheme formulas supply the
generic ZF library.  A dummy point is needed because our notion of
validity uses assignments, so even an empty structure would be valid. -/
namespace LTF.HUGE.Standard.ZFC
open G CHOICE
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} (Z : ZFC r)
include Z

theorem ground (x₀ : X) : Henkin.ZFData r where
  pair := by
    have h := Z.satisfies.zf .pair (fun _ => x₀)
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.holds_orF,B.Fm.setAt] at h
    exact h
  sep := Z.cut
  ext := fun _ _ => Z.extensionality
  foundation := by
    have h := Z.satisfies.zf .foundation (fun _ => x₀)
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_emptyAt,B.holds_andF,B.Fm.setAt] at h
    rintro a ⟨x,hx⟩
    exact h a x hx
  union := by
    have h := Z.satisfies.zf .union (fun _ => x₀)
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.setAt] at h
    exact h
  power := by
    have h := Z.satisfies.zf .power (fun _ => x₀)
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.Fm.setAt] at h
    exact h
  infinity := by
    have h := Z.satisfies.zf .infinity (fun _ => x₀)
    simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_andF,B.holds_emptyAt,
      B.holds_succAt,B.Fm.setAt] at h
    obtain ⟨t,⟨z,e,m⟩,u⟩ := h
    refine ⟨t,⟨z,m,e⟩,?_⟩
    intro x hx
    obtain ⟨y,n,l⟩ := u x hx
    exact ⟨y,l,n⟩
  repl := Z.images

theorem base (x₀ : X) : CHOICE.Base r := (Z.ground x₀).base

theorem natural (x : X) : Arithmetic.Natural r x ↔ InOmega r x := by
  rw [TOP3.Critical.natural]
  constructor
  · intro h t zero step
    obtain ⟨z,hz⟩ := (Z.ground x).empty
    apply h t
    refine ⟨⟨z,zero z hz,hz⟩,?_⟩
    intro i hi
    obtain ⟨j,s⟩ := (Z.ground x).next i
    exact ⟨j,step i hi j s,s⟩
  intro h t k
  apply h t
  · intro z hz
    obtain ⟨u,m,e⟩ := k.1
    rw [Z.extensionality (a := z) (b := u) (fun v => iff_of_false (hz v) (e v))]
    exact m
  intro i hi j s
  obtain ⟨v,m,n⟩ := k.2 i hi
  rw [Z.successor_unique s n]
  exact m

#print axioms base
#print axioms natural
end LTF.HUGE.Standard.ZFC
