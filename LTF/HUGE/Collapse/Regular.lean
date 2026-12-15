import LTF.HUGE.Collapse.Small

/-! Move regularity upwards along a single order-type constraint.
The two simultaneous closure tests are the graph itself and the
witnesses that its range is cofinal. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {m g s : X}

namespace Seed
variable (S : Seed r I U k t)
include S

theorem pick {R : X → X → Prop} (p : D2 r R) :
    Large r U (fun x => ∀ i, r i x → (∃ y, r y t ∧ R i y) → ∃ y, r y x ∧ R i y) := by
  let P := fun i x => (∃ y, r y t ∧ R i y) → ∃ y, r y x ∧ R i y
  have d : D2 r P := by
    intro Γ sc i x u v
    unfold P
    apply TypedPure.imp
    · apply TypedPure.ex
      exact .both (.mem .top (par t)) (p (.wk u) .top)
    apply TypedPure.ex
    exact .both (.mem .top (.wk v)) (p (.wk u) .top)
  apply S.diag d
  intro i _
  by_cases h : ∃ y, r y t ∧ R i y
  · obtain ⟨y,e,w⟩ := h
    exact (S.point e).mono (fun _ a _ => ⟨y,a,w⟩)
  exact S.F.every (fun _ _ w => False.elim (h w))

theorem pick₂ {R : X → X → X → Prop} (p : D3 r R) :
    Large r U (fun x => ∀ i, r i x → ∀ j, r j x →
      (∃ y, r y t ∧ R i j y) → ∃ y, r y x ∧ R i j y) := by
  let P := fun i j x => (∃ y, r y t ∧ R i j y) → ∃ y, r y x ∧ R i j y
  have d : D3 r P := by
    intro Γ sc i j x u v w
    unfold P
    apply TypedPure.imp
    · apply TypedPure.ex
      exact .both (.mem .top (par t)) (p (.wk u) (.wk v) .top)
    apply TypedPure.ex
    exact .both (.mem .top (.wk w)) (p (.wk u) (.wk v) .top)
  apply S.diag₂ d
  intro i _ j _
  by_cases h : ∃ y, r y t ∧ R i j y
  · obtain ⟨y,e,w⟩ := h
    exact (S.point e).mono (fun _ a _ => ⟨y,a,w⟩)
  exact S.F.every (fun _ _ w => False.elim (h w))

theorem closeMap (m : MapsTo r f a b) (s : Sub r b t) :
    Large r U (fun x => ∀ i, r i x → ∀ y, Reads r f i y → r y x) := by
  have p : D2 r (Reads r f) := fun u v => .reads (par f) u v
  apply (S.pick p).mono
  intro x h i l y e
  obtain ⟨z,n,j⟩ := h i l ⟨y,s y (value m e),e⟩
  exact unique m j e ▸ n

end Seed

namespace Curve
variable (C : Curve r x b a g)
include C

theorem pullBound (Z : Kit r) (p : Regular r a) (l : r c x) (n : r c b)
    (m : MapsTo r f c b) (cl : ∀ i, r i x → ∀ y, Reads r f i y → r y x) :
    ∃ z, r z x ∧ r z b ∧ ∀ i, r i x → ∀ y, Reads r f i y → r y z := by
  obtain ⟨d,u,v⟩ := C.onto c l n
  have D := C.lower u v
  let R := fun i j => ∃ y z, Reads r g i y ∧ Reads r f y z ∧ Reads r g j z
  have q : D2 r R := by
    intro Γ sc i j h k
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.reads (par g) (.wk (.wk h)) (.wk .top))
      (.both (.reads (par f) (.wk .top) .top) (.reads (par g) (.wk (.wk k)) .top))
  have all : ∀ i, r i d → ∃ j, r j a ∧ R i j := by
    intro i h
    obtain ⟨y,e,_⟩ := D.total i h
    obtain ⟨yx,yc⟩ := D.out i h y e
    obtain ⟨z,w,zb⟩ := read m yc
    obtain ⟨j,jm,jz⟩ := C.onto z (cl y yx z w) zb
    exact ⟨j,jm,y,z,e,w,jz⟩
  obtain ⟨s,mf,law⟩ := Z.select d a q all
  obtain ⟨e,h,low⟩ := p d u s mf
  obtain ⟨z,j,_⟩ := C.total e h
  obtain ⟨zx,zb⟩ := C.out e h z j
  refine ⟨z,zx,zb,?_⟩
  intro i ix y w
  obtain ⟨i',l',gi⟩ := D.onto i ix (key m w)
  obtain ⟨j',w',jm⟩ := read mf l'
  obtain ⟨i₀,y₀,gu,r₀,gv⟩ := law i' j' w'
  have ei := D.same l' gu gi
  subst i₀
  have ey := unique m r₀ w
  subst y₀
  exact (C.ord j' jm e h y z gv j).mp (low i' j' w')

end Curve

namespace Seed
variable (S : Seed r I U k t)
include S

theorem regularStep (p : Regular r a) (u : Ordinal r a) (v : Ordinal r b) (subt : Sub r b t)
    (tr : Large r U (fun x => TraceType r x b a)) : Regular r b := by
  intro c l f m
  let R := fun z i => ∃ y, Reads r f i y ∧ ¬ r y z
  have q : D2 r R := by
    intro Γ sc z i h j
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par f) (.wk j) .top) (.neg (.mem .top (.wk h)))
  obtain ⟨x,_,⟨⟨d,e⟩,cl⟩,test⟩ :=
    (((tr.both (S.point (subt c l)) S.F).both (S.closeMap m subt) S.F).both
      (S.pick q) S.F).witness S.F
  obtain ⟨g,C⟩ := curve u v d
  obtain ⟨z,zx,zb,h⟩ := C.pullBound S.Z p e l m cl
  refine ⟨z,zb,?_⟩
  intro i y w
  apply Classical.byContradiction
  intro no
  obtain ⟨j,jx,n,gn,miss⟩ := test z zx ⟨i,subt _ (v.1 c l i (key m w)),y,w,no⟩
  exact miss (h j jx n gn)

end Seed
#print axioms Seed.regularStep
end LTF.HUGE.Standard.Collapse
