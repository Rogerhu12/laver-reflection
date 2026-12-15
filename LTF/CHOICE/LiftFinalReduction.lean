import LTF.CHOICE.Scope
import LTF.CHOICE.LiftFinalOrder

/-! The evaluation graph on the quotient is a surjective order
presentation of the actual collapse in the smaller model. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}
namespace Final
variable (D : Final π d k l pool i) {x y : L.Cond}
include D

theorem reduce (R : Residual π C S) {Q : Poset C.mem}
    (pres : Presents C.mem (C.eval d) (C.eval k) (C.eval l) Q)
    (reg : ∀ {G : P.Cond → Prop} (E : P.Context G), Regular E.mem (E.eval d))
    (room : ∀ z u v, C.mem u (C.eval k) → Reads C.mem (C.eval l) u v →
      OP C.mem u v z → C.Inside pool z) : Nonempty (Reduction R.tail Q) := by
  obtain ⟨e,h⟩ := S.sep (fun z => ¬ z = z) (.neg (.eq .root .root)) pool
  have empty (z : X) (m : r z e) : False := ((h z).mp m).2 rfl
  obtain ⟨f,g⟩ := defaultGraph C S L e i
  have low (x : L.Cond) (v : C.Universe) :
      Reads C.mem f (C.check S x.val) v ↔ ∃ n, Stock.Default r e x.val i n ∧ C.eval n = v := by
    apply (g _ _).trans
    constructor
    · rintro ⟨y,n,a,k',w⟩
      have eq : y = x := Subtype.ext (C.checkInject S _ _ k')
      subst y
      exact ⟨n,a,w⟩
    rintro ⟨n,a,w⟩
    exact ⟨x,n,a,rfl,w⟩
  have dp : Formula C.mem (Reads C.mem f) := by
    intro Γ instScope x y hx hy
    exact TypedPure.reads (.param f) hx hy
  have total (z : C.Universe) (mz : C.mem z R.tail.base) : ∃ y, C.mem y Q.base ∧ Reads C.mem f z y := by
    obtain ⟨x,_,rfl⟩ := (R.domain _).mp mz
    obtain ⟨n,m⟩ := Stock.defaultExists r e x.val i
    exact ⟨_,(pres.carrier _).mpr ((D.usable (x := x) empty reg m).2 C),
      (low x _).mpr ⟨n,m,rfl⟩⟩
  have one (z : C.Universe) (mz : C.mem z R.tail.base) (u v : C.Universe)
      (_ : C.mem u Q.base) (_ : C.mem v Q.base) (a : Reads C.mem f z u) (b : Reads C.mem f z v) :
      u = v := by
    obtain ⟨x,_,rfl⟩ := (R.domain _).mp mz
    obtain ⟨n,l,rfl⟩ := (low x u).mp a
    obtain ⟨m,k,rfl⟩ := (low x v).mp b
    exact congrArg C.eval (D.same (x := x) l k)
  obtain ⟨t,m,b⟩ := (C.base S).toSets.collect dp total one
  let send : R.tail.Cond → Q.Cond := fun z =>
    ⟨Classical.choose (total z.val z.property),(Classical.choose_spec (total z.val z.property)).1⟩
  have entry (z : R.tail.Cond) : Reads C.mem f z.val (send z).val :=
    (Classical.choose_spec (total z.val z.property)).2
  have read (z : R.tail.Cond) (y : C.Universe) : Reads C.mem t z.val y ↔ (send z).val = y := by
    have v := (b _ _).mpr ⟨z.property,(send z).property,entry z⟩
    exact ⟨fun w => single m v w,fun eq => eq ▸ v⟩
  refine ⟨⟨send,⟨t,m,read⟩,?_,?_⟩⟩
  · intro y
    have legal := (pres.carrier _).mp y.property
    have sub (z) (mz : C.mem z y.val) : C.Inside pool z := by
      obtain ⟨u,v,k',l',w⟩ := legal.typed z mz
      exact room z u v k' l' w
    obtain ⟨n,a,w⟩ := eligible S C reg legal sub
    obtain ⟨p,hp⟩ := C.gen.inhabited
    obtain ⟨x,l',d'⟩ := D.add p n a
    have hx : H (π.down x) := by rwa [l']
    let z := R.name x hx
    refine ⟨z,Subtype.ext ((read z y.val).mp ?_)⟩
    exact (b _ _).mpr ⟨z.property,y.property,(low x _).mpr ⟨n,.inl d',w⟩⟩
  intro z w
  obtain ⟨x,hx,rfl⟩ := R.names z
  obtain ⟨y,hy,rfl⟩ := R.names w
  obtain ⟨n,a,b'⟩ := (low x _).mp (entry (R.name x hx))
  obtain ⟨m,c,d'⟩ := (low y _).mp (entry (R.name y hy))
  rw [R.compare,pres.order,← b',← d']
  exact D.compare C empty a c hx hy

end Final
#print axioms Final.reduce
end LTF.CHOICE.Lift
