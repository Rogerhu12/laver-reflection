import LTF.HUGE.Axioms

/-! Compare the selected fixed formulas to the ordinary ZF library.
Empty set, foundation and infinity use different bound names. In the
infinity formula the two conjunctions also list their terms in the
opposite order. We compare their satisfaction under every assignment. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm ZAx holds_andF holds_orF holds_exF holds_iffF holds_emptyAt holds_succAt)
open LTF.B.ZFHelpers (bindBelow)
open Entries

variable {X : Type} {r : X → X → Prop} {p : Fm}

theorem bindTrue (v : TrueIn r p) (n : Nat) : TrueIn r (bindBelow p n) := by
  induction n with
  | zero => exact v
  | succ i ih =>
    rw [bindBelow]
    split
    · exact fun s d => ih (Fm.setAt s i d)
    exact ih

namespace ZFC
variable (z : ZFC r)
include z

theorem emptySet : TrueIn r ZAx.empty.form := by
  intro s
  have a := z.voidForm s
  simp only [emptyForm,noneAt,holds_exF,Fm.Holds,Fm.setAt,↓reduceIte,
    ite_eq_right (show (0 : Nat) ≠ 1 by decide)] at a
  simpa only [ZAx.form,holds_exF,holds_emptyAt,Fm.setAt,↓reduceIte] using a

theorem regularity : TrueIn r ZAx.foundation.form := by
  intro s
  have a := z.regularForm s
  simp only [foundationForm,noneAt,holds_exF,holds_andF,Fm.Holds,Fm.setAt,↓reduceIte,
    ite_eq_right (show (0 : Nat) ≠ 1 by decide)] at a
  simpa only [ZAx.form,holds_emptyAt,holds_exF,holds_andF,Fm.Holds,Fm.setAt,↓reduceIte,
    ite_eq_right (show (0 : Nat) ≠ 1 by decide)] using a

theorem infinitySet : TrueIn r ZAx.infinity.form := by
  intro s
  have a := z.infiniteForm s
  simp only [infinityForm,noneAt,holds_exF,holds_andF,holds_iffF,holds_orF,
    Fm.Holds,Fm.setAt,↓reduceIte] at a
  simp only [ZAx.form,holds_exF,holds_andF,holds_emptyAt,holds_succAt,B.IsSucc,
    Fm.Holds,Fm.setAt,↓reduceIte]
  obtain ⟨u,⟨e,m,f⟩,step⟩ := a
  refine ⟨u,⟨e,f,m⟩,?_⟩
  intro x h
  obtain ⟨y,a,b⟩ := step x h
  exact ⟨y,b,a⟩

/-- All original ordinary ZF theorems are available in the new models. -/
theorem satisfies : B.Satisfies r .zf := by
  constructor
  · intro a
    cases a with
    | ext => exact z.extForm
    | empty => exact z.emptySet
    | pair => exact z.pairForm
    | union => exact z.unionForm
    | power => exact z.powerForm
    | infinity => exact z.infinitySet
    | foundation => exact z.regularity
    | sep a => exact bindTrue (z.separationFor a) _
    | repl a => exact bindTrue (z.replacementFor a) _
  intro _ bad
  cases bad

theorem extensionality {a b : X} (h : ∀ i, r i a ↔ r i b) : a = b :=
  B.extensionality_of_zf z.satisfies h

theorem successor_unique {a b c : X} (u : B.IsSucc r a b) (v : B.IsSucc r a c) : b = c :=
  z.extensionality fun x => (u x).trans (v x).symm

#print axioms satisfies
#print axioms successor_unique
end ZFC

theorem importZF {t : B.Tape} (h : B.check .zf t p = true) : Proved p :=
  completeness (fun _ _ z => B.check_sound z.satisfies h)

#print axioms importZF
end LTF.HUGE.Standard
