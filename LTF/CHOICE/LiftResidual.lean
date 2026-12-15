import LTF.CHOICE.Scope
import LTF.CHOICE.LiftWitness

/-! The quotient carrier is the reflexive part of the internal
relation on checked conditions. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}

structure Residual (π : Projection P.order L.order) (C : P.Context H) (S : Base r) where
  tail : Poset C.mem
  domain : ∀ z, C.mem z tail.base ↔ ∃ x : L.Cond, H (π.down x) ∧ C.check S x.val = z
  graph : ∀ x y : L.Cond, Reads C.mem tail.graph (C.check S x.val) (C.check S y.val) ↔
    π.Quot H x y

theorem residual (e : Stored π cut) (C : P.Context H) (S : Base r) :
    Nonempty (Residual π C S) := by
  obtain ⟨f,g⟩ := quotientGraph e C S
  have dp : TypedPure C.mem id (fun z => Reads C.mem f z z) := TypedPure.reads (.param f) .root .root
  obtain ⟨b,k⟩ := (C.base S).sep _ dp (C.check S L.base)
  have carrier (z) : C.mem z b ↔ ∃ x : L.Cond, H (π.down x) ∧ C.check S x.val = z := by
    apply (k z).trans
    constructor
    · rintro ⟨m,a⟩
      obtain ⟨x,h,rfl⟩ := (C.checkTrace S _ _).mp m
      exact ⟨⟨x,h⟩,π.quotSource C.gen.toFilter ((g ⟨x,h⟩ ⟨x,h⟩).mp a),rfl⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨((C.initial S).edge _ _).mp x.property,(g x x).mpr (π.quotOfLe h (L.order.refl _))⟩
  refine ⟨⟨⟨b,f,fun z m => ((k z).mp m).2,?_⟩,carrier,g⟩⟩
  intro x y z mx my mz a b'
  obtain ⟨u,_,rfl⟩ := (carrier _).mp mx
  obtain ⟨v,_,rfl⟩ := (carrier _).mp my
  obtain ⟨w,_,rfl⟩ := (carrier _).mp mz
  exact (g u w).mpr (π.quotTrans C.gen.toFilter ((g u v).mp a) ((g v w).mp b'))

namespace Residual
variable (R : Residual π C S)

noncomputable def name (x : L.Cond) (h : H (π.down x)) : R.tail.Cond :=
  ⟨C.check S x.val,(R.domain _).mpr ⟨x,h,rfl⟩⟩

theorem names (z : R.tail.Cond) : ∃ x h, R.name x h = z := by
  obtain ⟨x,h,m⟩ := (R.domain _).mp z.property
  exact ⟨x,h,Subtype.ext m⟩

theorem compare (x y : L.Cond) (h : H (π.down x)) (k : H (π.down y)) :
    R.tail.order.le (R.name x h) (R.name y k) ↔ π.Quot H x y := R.graph x y

end Residual

#print axioms residual
end LTF.CHOICE.Lift
