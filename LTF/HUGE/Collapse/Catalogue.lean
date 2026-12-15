import LTF.HUGE.Collapse.StageSize
import LTF.HUGE.Collapse.Chain

/-! A single set L of enumerations of the rank stages below t. The
coordinate hull consists of their values at pairs of indices from x.
No bijection between t and the whole rank initial segment is needed. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L M g : X}

def Lists (r : X → X → Prop) (B : Base r) (t i f : X) :=
  ∃ a V, r a t ∧ B.stage i = V ∧ Onto r f a V

structure Catalogue (r : X → X → Prop) (t L : X) : Prop where
  Z : Kit r
  lim : Limit r t
  graph : GraphOn r L t
  lists : ∀ i f, Reads r L i f → Lists r Z.B t i f

def Indexed (r : X → X → Prop) (L i j z : X) := ∃ f, Reads r L i f ∧ Reads r f j z

def Hull (r : X → X → Prop) (L x z : X) :=
  ∃ i j, r i x ∧ r j x ∧ Indexed r L i j z

theorem indexedDef : D3 r (Indexed r L) := by
  intro Γ sc i j z u v w
  unfold Indexed
  apply TypedPure.ex
  exact .both (.reads (par L) (.wk u) .top) (.reads .top (.wk v) (.wk w))

theorem hullDef : D2 r (Hull r L) := by
  intro Γ sc x z v w
  unfold Hull
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk v)))
    (.both (.mem .top (.wk (.wk v))) (indexedDef (.wk .top) .top (.wk (.wk w))))

theorem Good.catalogue (p : Good r t) (Z : Kit r) (h : Limit r t) : ∃ L, Catalogue r t L := by
  have d : D2 r (Lists r Z.B t) := by
    intro Γ sc i f u v
    unfold Lists
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (par t)) (.both (Z.B.stageDef (.wk (.wk u)) .top)
      (ontoDef (.wk (.wk v)) (.wk .top) .top))
  have ex : ∀ i, r i t → ∃ f, Lists r Z.B t i f := by
    intro i l
    obtain ⟨a,f,m,n⟩ := (p.stages Z h.1 i l).enumerate Z h.1 ⟨i,l⟩
    exact ⟨f,a,_,m,rfl,n⟩
  obtain ⟨_,L,m,n⟩ := Z.collect t d ex
  exact ⟨L,Z,h,⟨m.1,m.2.1⟩,n⟩

namespace Catalogue
variable (C : Catalogue r t L)
include C

theorem atMost (l : r i t) (p : Indexed r L i j y) (q : Indexed r L i j z) : y = z := by
  obtain ⟨f,u,v⟩ := p
  obtain ⟨g,w,n⟩ := q
  obtain ⟨_,_,same⟩ := C.graph.2 i l
  have e := (same _ w).trans (same _ u).symm
  subst g
  obtain ⟨_,_,_,_,m,_⟩ := C.lists i f u
  exact unique m v n

theorem indexValue (l : r i t) (p : Indexed r L i j y) : r y (C.Z.B.stage t) := by
  obtain ⟨f,u,v⟩ := p
  obtain ⟨_,_,_,rfl,m,_⟩ := C.lists i f u
  exact C.Z.B.stageMono C.lim.1 l y (value m v)

theorem find (m : r z (C.Z.B.stage t)) :
    ∃ i j, r i t ∧ r j t ∧ Indexed r L i j z := by
  obtain ⟨i,l,h⟩ := (C.Z.B.finalStage C.lim z).mp m
  obtain ⟨f,e,_⟩ := C.graph.2 i l
  obtain ⟨a,_,s,rfl,_,o⟩ := C.lists i f e
  obtain ⟨j,b,g⟩ := o z h
  exact ⟨i,j,l,C.lim.1.1 a s j b,f,e,g⟩

theorem sub (s : Sub r x t) (p : Hull r L x z) : r z (C.Z.B.stage t) := by
  obtain ⟨i,j,u,_,n⟩ := p
  exact C.indexValue (s i u) n

theorem hullSet (s : Sub r x t) : Row r (Hull r L x) := by
  obtain ⟨M,h⟩ := C.Z.cut (C.Z.B.stage t) (P := Hull r L x) (fun z => hullDef (par x) z)
  exact ⟨M,fun z => (h z).trans ⟨And.right,fun p => ⟨C.sub s p,p⟩⟩⟩

theorem ordinal (m : r i t) : r i (C.Z.B.stage t) := by
  apply (C.Z.B.memStage C.lim.1 i).mpr
  rw [C.Z.B.rankOrdinal (C.lim.1.down m)]
  exact m

end Catalogue
#print axioms Good.catalogue
#print axioms Catalogue.hullSet
end LTF.HUGE.Standard.Collapse
