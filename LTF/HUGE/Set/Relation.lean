import LTF.HUGE.ZF
import LTF.CHOICE.Vaught
import LTF.TOP2.LanguageSeparation

/-! Represent a binary relation in slots 0 and 1.  The assignment
outside the two slots contains precisely the parameters used by the
open formula.  Later alterations above its span are immaterial. -/
namespace LTF.HUGE.Standard
open LTF.CHOICE LTF.CHOICE.ImageFormula
open B.Fm (Holds setAt)
open B.ZFHelpers (span above)
variable {X : Type} {r : X → X → Prop}

namespace ZFC
variable (Z : ZFC r)
include Z
theorem cut : CutsFor r := by
  intro P h D
  obtain ⟨s,p,g⟩ := ImageFormula.image D h
  obtain ⟨A,a⟩ := TOP2.separate (Z.satisfies.zf (.sep p)) s D
  exact ⟨A,fun x => (a x).trans (and_congr_right fun _ => g x)⟩
end ZFC

namespace Relations
def Parameters (p : B.Fm) (a b : Nat → X) :=
  ∀ i, 2 ≤ i → i < span p → b i = a i

variable {a b : Nat → X} {p : B.Fm}
theorem Parameters.write (t : Parameters p a b) {i : Nat}
    (e : i < 2 ∨ span p ≤ i) (x : X) : Parameters p a (setAt b i x) := by
  intro j hj dj
  rw [setAt,ite_eq_right (by omega : j ≠ i)]
  exact t j hj dj

def Represents (r : X → X → Prop) (F : X → X → Prop) (a : Nat → X) (p : B.Fm) :=
  ∀ b, Parameters p a b → (Holds r b p ↔ F (b 0) (b 1))

theorem represent (x₀ : X) (F : X → X → Prop)
    (d : TypedPure r id (fun z : X × X => F z.2 z.1)) :
    ∃ a p, Represents r F a p := by
  let L := fun (x : X) (s : Nat → X) => s 0 = x
  have h : Slots (id : X → X) 1 L := by
    intro u j
    cases SlotVar.simple j with
    | param x => exact .inl ⟨x,fun _ => rfl⟩
    | root => exact .inr ⟨0,by decide,fun _ _ eq => eq⟩
  have g : Stable 1 L := by
    intro x b eq i hi y
    unfold L
    rw [setAt,ite_eq_right (by omega : 0 ≠ i)]
    exact eq
  obtain ⟨k,_,s,p,v⟩ := ImageFormula.express x₀ d h.bind g.bind 2 (Nat.le_refl _)
  refine ⟨s,p,?_⟩
  intro b f
  let t := setAt (setAt s 0 (b 0)) 1 (b 1)
  have same : Holds r b p ↔ Holds r t p := by
    apply B.Fm.holds_congr
    intro i hi
    by_cases h0 : i = 0
    · simp [t,setAt,h0]
    by_cases h1 : i = 1
    · simp [t,setAt,h1]
    have bound : i < span p := by
      apply Nat.lt_of_not_ge
      intro no
      rw [above no] at hi
      contradiction
    simpa [t,setAt,h0,h1] using f i (by omega) bound
  apply same.trans
  apply v (b 1,b 0) t
  · simp [ImageFormula.Bind,L,t,setAt]
  intro i hi _
  simp [t,setAt,show i ≠ 0 by omega,show i ≠ 1 by omega]
#print axioms represent
end Relations
end LTF.HUGE.Standard
