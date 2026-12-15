import LTF.CHOICE.CollapseRecovery

/-! Initial segments closed under slices contain the graphs of
all functions between their own sets.  This is applied before
adjoining the second factor of the collapse. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {inc : X → Y}
  {f i x d K : X} {t : Y}

theorem oldRead (I : Initial r s inc) :
    Reads r f i x ↔ Reads s (inc f) (inc i) (inc x) := by
  refine ⟨I.read_up,?_⟩
  intro e
  obtain ⟨j,y,h,q,m⟩ := oldEntry I e
  rwa [I.inject j i h,I.inject y x q] at m

theorem mapBack (I : Initial r s inc) (n : MapsTo s (inc f) (inc d) (inc K)) :
    MapsTo r f d K := by
  refine ⟨?_,?_,fun i x e => (I.edge _ _).mpr (n.2.2 _ _ (I.read_up e))⟩
  · intro p m
    obtain ⟨u,v,h,o⟩ := n.1 _ ((I.edge _ _).mp m)
    obtain ⟨i,x,rfl,rfl,op⟩ := I.pair_down o
    exact ⟨i,x,(I.edge _ _).mpr h,op⟩
  intro i mi
  obtain ⟨y,e,one⟩ := n.2.1 _ ((I.edge _ _).mp mi)
  obtain ⟨x,rfl⟩ := I.down K y (n.2.2 _ _ e)
  exact ⟨x,(oldRead I).mpr e,fun z q => I.inject z x (one _ (I.read_up q))⟩

theorem mapSlice (I : Initial r s inc) (S : Sets r) (T : Sets s)
    (cut : Slice r (fun z => s (inc z) t)) (n : MapsTo s t (inc d) (inc K)) :
    ∃ f, MapsTo r f d K ∧ inc f = t := by
  obtain ⟨b,md,mk,cl⟩ := S.rows.common d K
  obtain ⟨a,box⟩ := S.rows.box b
  obtain ⟨f,h⟩ := cut a
  have eq : inc f = t := by
    apply T.ext
    intro z
    constructor
    · intro m
      obtain ⟨p,rfl⟩ := I.down f z m
      exact ((h p).mp ((I.edge p f).mpr m)).2
    intro m
    obtain ⟨u,v,l,o⟩ := n.1 z m
    obtain ⟨i,rfl⟩ := I.down d u l
    have k := n.2.2 _ _ ⟨z,m,o⟩
    obtain ⟨x,rfl⟩ := I.down K v k
    obtain ⟨p,mp,q⟩ := box i x (cl _ md _ ((I.edge _ _).mpr l))
      (cl _ mk _ ((I.edge _ _).mpr k))
    rw [T.pairEq o (I.pair_up q)] at m ⊢
    exact (I.edge _ _).mp ((h p).mpr ⟨mp,m⟩)
  exact ⟨f,mapBack I (by rwa [eq]),eq⟩

/-- The unchanged order of the second factor inside the first extension. -/
def oldOrder (I : Initial r s inc) (P : LTF.CHOICE.Poset r) : LTF.CHOICE.Poset s where
  base := inc P.base
  graph := inc P.graph
  refl := by
    intro x mx
    obtain ⟨a,rfl⟩ := I.down P.base x mx
    exact I.read_up (P.refl a ((I.edge _ _).mpr mx))
  trans := by
    intro x y z mx my mz e q
    obtain ⟨a,rfl⟩ := I.down P.base x mx
    obtain ⟨b,rfl⟩ := I.down P.base y my
    obtain ⟨c,rfl⟩ := I.down P.base z mz
    exact I.read_up (P.trans ((I.edge _ _).mpr mx) ((I.edge _ _).mpr my)
      ((I.edge _ _).mpr mz) ((oldRead I).mpr e) ((oldRead I).mpr q))

#print axioms mapSlice
end LTF.CHOICE.Collapse
