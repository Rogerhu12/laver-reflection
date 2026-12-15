import LTF.HUGE.Collapse.Diagonal

/-! Order enumerations may be restricted to any initial segment of
their domain. Extra entries of the graph are ignored. The comparison
argument uses a definable set of disagreement indices. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {h g w : X}

structure Curve (r : X → X → Prop) (x b k f : X) : Prop where
  dom : Ordinal r k
  cod : Ordinal r b
  total : FunctionalOn r (Reads r f) k
  out : ∀ i, r i k → ∀ y, Reads r f i y → r y x ∧ r y b
  onto : ∀ y, r y x → r y b → ∃ i, r i k ∧ Reads r f i y
  ord : ∀ i, r i k → ∀ j, r j k → ∀ y z, Reads r f i y → Reads r f j z → (r i j ↔ r y z)

theorem curve (p : Ordinal r k) (q : Ordinal r b) (tr : TraceType r x b k) :
    ∃ f, Curve r x b k f := by
  obtain ⟨u,f,h,⟨⟨m,n⟩,_⟩,j⟩ := tr
  exact ⟨f,p,q,m.2.1,fun _ _ y e => (h y).mp (value m e),
    fun y a c => n y ((h y).mpr ⟨a,c⟩),fun i l s d y z a c => j i l s d y z ⟨a,c⟩⟩

namespace Curve
variable (C : Curve r x b k f)
include C

theorem same (l : r i k) (m : Reads r f i y) (n : Reads r f i z) : y = z := by
  obtain ⟨_,_,p⟩ := C.total i l
  exact (p _ m).trans (p _ n).symm

theorem lower (l : r i k) (m : Reads r f i y) : Curve r x y i f := by
  refine ⟨C.dom.down l,C.cod.down (C.out i l y m).2,fun j t => C.total j (C.dom.1 i l j t),
    ?_,?_,?_⟩
  · intro j a z e
    have t := C.dom.1 i l j a
    exact ⟨(C.out j t z e).1,(C.ord j t i l z y e m).mp a⟩
  · intro z a e
    have q := C.cod.1 y (C.out i l y m).2 z e
    obtain ⟨j,t,n⟩ := C.onto z a q
    exact ⟨j,(C.ord j t i l z y n m).mpr e,n⟩
  · exact fun p u q v => C.ord p (C.dom.1 i l p u) q (C.dom.1 i l q v)

theorem agree (Z : Kit r) (D : Curve r x b h g) :
    ∀ i, r i k → r i h → ∀ u v, Reads r f i u → Reads r g i v → u = v := by
  let P := fun i => r i h → ∀ u v, Reads r f i u → Reads r g i v → u = v
  have p : D1 r P := by
    intro Γ sc s a
    unfold P
    apply TypedPure.imp (.mem a (par h))
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.reads (par f) (.wk (.wk a)) (.wk .top))
      (.imp (.reads (par g) (.wk (.wk a)) .top) (.eq (.wk .top) .top))
  apply Z.inductionOn k p
  intro i ik ih il u v fu gv
  obtain ⟨ux,ub⟩ := C.out i ik u fu
  obtain ⟨vx,vb⟩ := D.out i il v gv
  rcases C.cod.2.2 u v ub vb with eq|uv|vu
  · exact eq
  · obtain ⟨j,ji,gu⟩ := (D.lower il gv).onto u ux uv
    have jk := C.dom.1 i ik j ji
    obtain ⟨z,fz,_⟩ := C.total j jk
    have e := ih j ji jk (D.dom.1 i il j ji) z u fz gu
    subst z
    exact False.elim (Z.ir u ((C.ord j jk i ik u u fz fu).mp ji))
  · obtain ⟨j,ji,fv⟩ := (C.lower ik fu).onto v vx vu
    have jh := D.dom.1 i il j ji
    obtain ⟨z,gz,_⟩ := D.total j jh
    have e := ih j ji (C.dom.1 i ik j ji) jh v z fv gz
    subst z
    exact False.elim (Z.ir v ((D.ord j jh i il v v gz gv).mp ji))

theorem maximal (Z : Kit r) (D : Curve r x b h g) : ¬ r k h := by
  intro l
  obtain ⟨y,gy,_⟩ := D.total k l
  obtain ⟨u,v⟩ := D.out k l y gy
  obtain ⟨i,m,fy⟩ := C.onto y u v
  have ih := D.dom.1 k l i m
  obtain ⟨z,gz,_⟩ := D.total i ih
  have e := C.agree Z D i m ih y z fy gz
  subst z
  exact Z.ir y ((D.ord i ih k l y y gz gy).mp m)

theorem lengthEq (Z : Kit r) (D : Curve r x b h g) : k = h := by
  rcases Z.B.compareOrd C.dom D.dom with e|e|e
  · exact e
  · exact False.elim (C.maximal Z D e)
  exact False.elim (D.maximal Z C e)

theorem hit (Z : Kit r) (l : r y x) (m : r y b) (D : Curve r x y h g) :
    r h k ∧ Reads r f h y := by
  obtain ⟨i,u,v⟩ := C.onto y l m
  have e := (C.lower u v).lengthEq Z D
  subst i
  exact ⟨u,v⟩

end Curve
#print axioms Curve.lengthEq
#print axioms Curve.hit
end LTF.HUGE.Standard.Collapse
