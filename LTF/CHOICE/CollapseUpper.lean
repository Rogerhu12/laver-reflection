import LTF.CHOICE.CollapseLower
import LTF.CHOICE.CollapseRepresent

/-! The values of old names do not exceed the old rank bound.
Together with the low-name construction this identifies the two
rank segments and proves preservation of strong inaccessibility. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d V F : X} {T J R : C.Universe}

theorem rankStep (h : Levels r d V F) (lim : Limit r d) (tab : C.Table B V T)
    (g : Levels C.mem (C.check B d) R J) {i : C.Universe}
    (mi : C.mem i (C.check B d))
    (ih : ∀ j, C.mem j i → Ranked C.mem (C.check B F) T J j) :
    Ranked C.mem (C.check B F) T J i := by
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B _ _).mp mi
  obtain ⟨A,m⟩ := h.total a ma
  intro x mx
  obtain ⟨y,my,rfl⟩ := (C.namedAt B h lim.1 tab (.inl ma) m x).mp mx
  obtain ⟨j,W,mj,e,sub⟩ := (h.rule _ _ m _).mp my
  have low := lim.1.1 a ma j mj
  have cl := h.closed (lim.1.down low) e
  have mj' := ((C.initial B).edge _ _).mp mj
  have low' := ((C.initial B).edge _ _).mp low
  obtain ⟨Y,u⟩ := g.total _ mi
  obtain ⟨Z,v⟩ := g.total _ low'
  refine ⟨Y,u,(g.rule _ _ u _).mpr ⟨_,Z,mj',v,?_⟩⟩
  intro z mz
  obtain ⟨b,_,_,⟨p,mp,c,_,o,_,pair⟩,rfl⟩ := (C.entries z y).mp mz
  have mb := cl _ (cl _ (sub p mp) _ ((pair c).mpr (.inl rfl))) _ ((o b).mpr (.inl rfl))
  apply (g.atHeight (.inl low') v _).mp
  apply ih _ mj'
  exact (C.namedAt B h lim.1 tab (.inl low) e _).mpr ⟨b,mb,rfl⟩

theorem upperLevel (h : Levels r d V F) (lim : Limit r d) (tab : C.Table B V T)
    (g : Levels C.mem (C.check B d) R J) {x : C.Universe} (m : C.Inside V x) :
    C.mem x R := by
  have ord := C.checkOrdinal B d lim.1
  have all : ∀ i, C.mem i (C.check B d) → Ranked C.mem (C.check B F) T J i := by
    intro i mi
    apply Classical.byContradiction
    intro no
    obtain ⟨j,mj,bad,first⟩ := (C.base B).toSets.least
      (.neg (rankedPure C.mem (C.check B F) T J)) ord.1 ⟨i,mi,no⟩
    exact bad (C.rankStep B h lim tab g mj (fun k l => Classical.byContradiction (first k l)))
  obtain ⟨y,my,rfl⟩ := m
  obtain ⟨a,A,ma,e,m⟩ := h.earlier lim my
  have low := ((C.initial B).edge _ _).mp ma
  obtain ⟨Z,w,mz⟩ := all _ low _ ((C.namedAt B h lim.1 tab (.inl ma) e _).mpr ⟨y,m,rfl⟩)
  exact g.mono ord.1 low w g.atEnd _ mz

theorem preserveStrong (lim : Limit r d) (source : RankStage r d V)
    (small : r P.base V) (reg : ∀ x, r x V → RegularOn r x d)
    (target : RankStage C.mem (C.check B d) R) :
    (∀ x, C.mem x R ↔ C.Inside V x) ∧
      (∀ x, C.mem x R → RegularOn C.mem x (C.check B d)) ∧
      Regular C.mem (C.check B d) := by
  obtain ⟨F,h⟩ := levels source
  obtain ⟨J,g⟩ := levels target
  obtain ⟨T,tab⟩ := C.nameValues B V
  have t : C.Table B V T := tab
  have r' := C.smallRegular B h lim small reg
  have low (x) := C.lowerLevel B h lim t g small r' (x := x)
  exact ⟨fun x => ⟨low x,C.upperLevel B h lim t g⟩,
    fun x mx => C.insideRegular B h lim small reg (low x mx),r'⟩

#print axioms preserveStrong
end LTF.CHOICE.Poset.Context
