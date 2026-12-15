import LTF.CHOICE.Scope
import LTF.CHOICE.LiftAtomic

/-! Uniform forcing. The relation witnessing a formula is chosen
before the poset and before the filter. Its pure definition accepts
the carrier and order graph as ordinary set variables. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Γ Δ : Type} {r : X → X → Prop} {S : Panel X Γ}

abbrev Assertion (r : X → X → Prop) (Γ : Type) :=
  ∀ {P : Poset r} {H : P.Cond → Prop}, P.Context H → Γ → Prop

def Uniform (r : X → X → Prop) (S : Panel X Γ) (A : Assertion r Γ) :=
  ∃ R : X → X → Γ → X → Prop,
    (∀ {Δ : Type} [Scope X Δ] {d g p : Δ → X} {f : Δ → Γ},
      SlotVar id d → SlotVar id g → S.allows f → SlotVar id p →
      TypedPure r id (fun e => R (d e) (g e) (f e) (p e))) ∧
    (∀ (P : Poset r), Rows r → CutsFor r → ∀ e, P.order.Open (fun p => R P.base P.graph e p.val)) ∧
    ∀ {P : Poset r} {H : P.Cond → Prop} (C : P.Context H) e,
      A C e ↔ ∃ p : P.Cond, H p ∧ R P.base P.graph e p.val

namespace Uniform
variable {A B : Assertion r Γ}

theorem congr (a : Uniform r S A)
    (h : ∀ {P : Poset r} {H : P.Cond → Prop} (C : P.Context H) e, A C e ↔ B C e) :
    Uniform r S B := by
  obtain ⟨R,d,o,t⟩ := a
  exact ⟨R,d,o,fun C e => (h C e).symm.trans (t C e)⟩

theorem eq {x y : Γ → X} (a : S.Coord x) (b : S.Coord y) :
    Uniform r S (fun C e => C.eval (x e) = C.eval (y e)) := by
  refine ⟨fun d g e p => Raw.Equates r d g p (x e) (y e),?_,?_,?_⟩
  · intro Δ instScope d g p f u v h k
    exact Raw.equates u v k (a h) (b h)
  · intro P rows sep e p q l t
    change P.Equates p.val (x e) (y e) at t
    exact t.weaken rows sep p.property (Poset.belowOfLe l)
  intro P H C e
  exact C.eq_eval

theorem mem {x y : Γ → X} (a : S.Coord x) (b : S.Coord y) :
    Uniform r S (fun C e => C.mem (C.eval (x e)) (C.eval (y e))) := by
  refine ⟨fun d g e p => ∃ n, Raw.Active r d g (y e) p n ∧
    Raw.Equates r d g p (x e) n,?_,?_,?_⟩
  · intro Δ instScope d g p f u v h k
    apply TypedPure.ex
    exact .both (Raw.active (.wk u) (.wk v) (.wk (b h)) (.wk k) .top)
      (Raw.equates (.wk u) (.wk v) (.wk k) (.wk (a h)) .top)
  · rintro P rows sep e p q l ⟨n,t,f⟩
    change P.Active (y e) p.val n at t
    change P.Equates p.val (x e) n at f
    exact ⟨n,t.mono p.property (Poset.belowOfLe l),
      f.weaken rows sep p.property (Poset.belowOfLe l)⟩
  intro P H C e
  exact C.activeAt _ _

theorem both (a : Uniform r S A) (b : Uniform r S B) :
    Uniform r S (fun C e => A C e ∧ B C e) := by
  obtain ⟨R,d,o,t⟩ := a
  obtain ⟨T,g,l,v⟩ := b
  refine ⟨fun x y e p => R x y e p ∧ T x y e p,?_,?_,?_⟩
  · exact fun u w h k => .both (d u w h k) (g u w h k)
  · exact fun P row sep e _ _ m a => ⟨o P row sep e m a.1,l P row sep e m a.2⟩
  intro P H C e
  apply (and_congr (t C e) (v C e)).trans
  constructor
  · rintro ⟨⟨p,k,x⟩,⟨q,j,y⟩⟩
    obtain ⟨s,m,i,f⟩ := C.gen.meet k j
    exact ⟨s,m,o P C.rows C.sep e i x,l P C.rows C.sep e f y⟩
  exact fun ⟨p,h,x,y⟩ => ⟨⟨p,h,x⟩,p,h,y⟩

theorem neg (a : Uniform r S A) : Uniform r S (fun C e => ¬ A C e) := by
  obtain ⟨R,d,o,t⟩ := a
  refine ⟨fun x y e p => ∀ q, Raw.Below r x y q p → ¬ R x y e q,?_,?_,?_⟩
  · intro Δ instScope x y p f u v h k
    apply TypedPure.all
    exact .imp (Raw.below (.wk u) (.wk v) .top (.wk k))
      (.neg (d (.wk u) (.wk v) (S.weaken h) .top))
  · intro P rows sep e p q l m u k
    change P.Below u q.val at k
    exact m u (k.trans (Poset.belowOfLe l) p.property)
  intro P H C e
  apply (not_congr (t C e)).trans
  constructor
  · intro absent
    obtain ⟨p,m,b|b⟩ := Poset.chooseSide C (R P.base P.graph e) (by
      intro Δ instScope p h
      exact d (.param _) (.param _) (S.const e) h)
    · exact (absent ⟨p,m,b⟩).elim
    exact ⟨p,m,b⟩
  rintro ⟨p,m,b⟩ ⟨q,n,c⟩
  obtain ⟨s,_,i,j⟩ := C.gen.meet m n
  exact b _ (Poset.belowOfLe i) (o P C.rows C.sep e j c)

end Uniform
#print axioms Uniform.mem
#print axioms Uniform.neg
end LTF.CHOICE.Lift
