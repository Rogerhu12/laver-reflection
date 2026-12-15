import LTF.CHOICE.CollapseCompose

/-! The local DC jump in the smaller collapse extension.  There
are two maps: inclusion of the old objects and the lifted elementary
map.  Only the restriction of the latter to the given range is
required to have a graph in the larger extension. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {inc move : X → Y} {d K A : X}

structure Passage (r : X → X → Prop) (s : Y → Y → Prop) (inc move : X → Y)
    (d K : X) : Prop where
  indices : ∀ i, s i (inc d) ↔ ∃ j, r j d ∧ inc j = i
  subindices : ∀ i, r i d → ∀ k, s k (inc i) → ∃ l, r l i ∧ inc l = k
  values : ∀ y, s y (inc K) ↔ ∃ x, r x K ∧ inc x = y
  read : ∀ f i x, Reads r f i x ↔ Reads s (inc f) (inc i) (inc x)
  short : ∀ i, r i d → ∀ t, MapsTo s t (inc i) (inc K) →
    ∃ u, MapsTo r u i K ∧ inc u = t
  fixes : ∀ i, r i d → move i = inc i
  fixed : move d = inc d
  send : ∀ f i x, Reads r f i x → Reads s (move f) (move i) (move x)
  sendMap : ∀ f i, MapsTo r f i K → MapsTo s (move f) (move i) (move K)
  restriction : ∃ g, MapsTo s g (inc K) (move K) ∧
    ∀ x, r x K → Reads s g (inc x) (move x)

namespace Passage
variable (j : Passage r s inc move d K)
include j

theorem serial (p : Serial r d K (Reads r A)) :
    Serial s (inc d) (inc K) (Reads s (inc A)) := by
  intro i mi t m
  obtain ⟨k,mk,rfl⟩ := (j.indices i).mp mi
  obtain ⟨u,h,rfl⟩ := j.short k mk t m
  obtain ⟨x,mx,e⟩ := p k mk u h
  exact ⟨inc x,(j.values _).mpr ⟨x,mx,rfl⟩,(j.read A u x).mp e⟩

theorem sendHistory (S : Sets s) (c : Closed r d)
    {i t : X} {f h g : Y} (mi : r i d) (m : MapsTo r t i K)
    (hist : History s f (inc i) (inc t)) (n : MapsTo s h (inc d) (move K))
    (graph : ∀ x, r x K → Reads s g (inc x) (move x))
    (comp : ∀ k x y, Reads s f k x → Reads s g x y → Reads s h k y) :
    History s h (inc i) (move t) := by
  have mt := j.sendMap t i m
  rw [j.fixes i mi] at mt
  apply S.isHistory mt n
  intro k y e
  have mk := inDomain mt e
  obtain ⟨l,ml,rfl⟩ := j.subindices i mi k mk
  obtain ⟨x,rx,_⟩ := m.2.1 l ml
  have e' := j.send t l x rx
  rw [j.fixes l (c i mi l ml)] at e'
  rw [single mt e e']
  have inside := ((hist.read S.rows).mp ((j.read t l x).mp rx)).2
  exact comp _ _ _ inside (graph x (m.2.2 _ _ rx))

/-- The long history need not be an old set.  It is composed with
the restriction graph in the larger model. -/
theorem imageSolution (S : Sets s) (c : Closed r d) (ord : Ordinal s (inc d))
    {f : Y} (p : Solution s (inc d) (inc K) (Reads s (inc A)) f) :
    ∃ h, Solution s (move d) (move K) (Reads s (move A)) h := by
  obtain ⟨g,mg,graph⟩ := j.restriction
  obtain ⟨h,n,comp⟩ := S.compose p.1 mg
  rw [j.fixed]
  refine ⟨h,n,?_⟩
  intro i y e
  obtain ⟨k,mk,rfl⟩ := (j.indices i).mp (inDomain n e)
  have low := (j.indices _).mpr ⟨k,mk,rfl⟩
  obtain ⟨z,q,_⟩ := p.1.2.1 _ low
  obtain ⟨x,mx,rfl⟩ := (j.values z).mp (p.1.2.2 _ _ q)
  have image := comp _ _ _ q (graph x mx)
  rw [single n e image]
  obtain ⟨t,hist,allow⟩ := p.2 _ _ q
  obtain ⟨u,mu,rfl⟩ := j.short k mk t (hist.maps S.rows p.1 ord.1 low)
  exact ⟨move u,j.sendHistory S c mk mu hist n graph comp,
    j.send A u x ((j.read A u x).mpr allow)⟩

theorem jump (S : Sets s) (c : Closed r d) (ord : Ordinal s (inc d))
    {W : Y} (o : WellOrdered s (inc K) W)
    (reflect : (∃ h, Solution s (move d) (move K) (Reads s (move A)) h) →
      ∃ f, Solution r d K (Reads r A) f)
    (p : Serial r d K (Reads r A)) : ∃ f, Solution r d K (Reads r A) f := by
  obtain ⟨_,run⟩ := o.rule S ord (j.serial p)
  exact reflect (j.imageSolution S c ord run)

end Passage

#print axioms Passage.jump
end LTF.CHOICE.Collapse
