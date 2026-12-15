import LTF.CHOICE.Scope
import LTF.CHOICE.LiftUniform

/-! Closure under the logical operations, with a single ground relation
for every context and every filter. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Γ Δ : Type} {r : X → X → Prop} {S : Panel X Γ}

namespace Uniform
variable {A B : Assertion r Γ}

theorem either (a : Uniform r S A) (b : Uniform r S B) :
    Uniform r S (fun C e => A C e ∨ B C e) := by
  obtain ⟨R,d,o,t⟩ := a
  obtain ⟨T,g,l,v⟩ := b
  refine ⟨fun x y e p => R x y e p ∨ T x y e p,?_,?_,?_⟩
  · exact fun u w h k => .either (d u w h k) (g u w h k)
  · exact fun P row sep e _ _ m a => a.imp (o P row sep e m) (l P row sep e m)
  intro P H C e
  apply (or_congr (t C e) (v C e)).trans
  constructor
  · rintro (⟨p,h,u⟩|⟨p,h,u⟩)
    · exact ⟨p,h,.inl u⟩
    exact ⟨p,h,.inr u⟩
  rintro ⟨p,h,u|u⟩
  · exact .inl ⟨p,h,u⟩
  exact .inr ⟨p,h,u⟩

theorem imp (a : Uniform r S A) (b : Uniform r S B) :
    Uniform r S (fun C e => A C e → B C e) := by
  apply (a.both b.neg).neg.congr
  intro P H C e
  exact ⟨fun f x => Classical.byContradiction (fun h => f ⟨x,h⟩),fun h f => f.2 (h f.1)⟩

theorem iff' (a : Uniform r S A) (b : Uniform r S B) :
    Uniform r S (fun C e => A C e ↔ B C e) := by
  apply ((a.imp b).both (b.imp a)).congr
  intro P H C e
  exact iff_iff_implies_and_implies.symm

variable {F : ∀ {P : Poset r} {H : P.Cond → Prop} (C : P.Context H), Γ → C.Universe → Prop}

theorem ex (d : Uniform r S.add (fun C e => F C e.2 (C.eval e.1))) :
    Uniform r S (fun C e => ∃ x, F C e x) := by
  obtain ⟨R,a,l,m⟩ := d
  refine ⟨fun d g e p => ∃ x, R d g (x,e) p,?_,?_,?_⟩
  · intro Δ instScope d g p f u v h k
    apply TypedPure.ex
    exact a (f := fun z : X × Δ => (z.1,f z.2)) (.wk u) (.wk v)
      ⟨.top,S.weaken h⟩ (.wk k)
  · rintro P rows sep e p q j ⟨x,t⟩
    exact ⟨x,l P rows sep _ j t⟩
  intro P H C e
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨y,rfl⟩ := C.rep x
    obtain ⟨p,h,k⟩ := (m C (y,e)).mp t
    exact ⟨p,h,y,k⟩
  rintro ⟨p,h,y,k⟩
  exact ⟨C.eval y,(m C (y,e)).mpr ⟨p,h,k⟩⟩

theorem all (d : Uniform r S.add (fun C e => F C e.2 (C.eval e.1))) :
    Uniform r S (fun C e => ∀ x, F C e x) := by
  have b := ex (F := fun C e x => ¬ F C e x) d.neg
  apply b.neg.congr
  intro P H C e
  constructor
  · exact fun h x => Classical.byContradiction (fun a => h ⟨x,a⟩)
  rintro h ⟨x,f⟩
  exact f (h x)

end Uniform
#print axioms Uniform.all
end LTF.CHOICE.Lift
