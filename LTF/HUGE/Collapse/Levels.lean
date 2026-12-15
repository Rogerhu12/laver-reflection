import LTF.HUGE.Collapse.Geometry

/-! If the trace on b has order type a, the collapse maps the hull
inside V_b exactly onto V_a. For the reverse inclusion, pull a subset
back along the actual collapse graph and realize its trace in the hull. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {M V W g : X}

def AtLevels (r : X → X → Prop) (M f V W : X) :=
  (∀ u, r u M → r u W → ∀ v, Reads r f u v → r v V) ∧
  ∀ v, r v V → ∃ u, r u M ∧ r u W ∧ Reads r f u v

theorem levelsDef : D2 r (AtLevels r M f) := by
  intro Γ sc V W g h
  unfold AtLevels
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (par M))
    apply TypedPure.imp (.mem .top (.wk h))
    apply TypedPure.all
    exact .imp (.reads (par f) (.wk .top) .top) (.mem .top (.wk (.wk g)))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk g))
  apply TypedPure.ex
  exact .both (.mem .top (par M))
    (.both (.mem .top (.wk (.wk h))) (.reads (par f) .top (.wk .top)))

namespace Geometry
variable (H : Geometry r t x M) (C : Mostowski r M f)
include H C

theorem levelStep (E : Curve r x b a g)
    (ih : ∀ i, r i a → ∀ j, Reads r g i j →
      AtLevels r M f (H.Z.B.stage i) (H.Z.B.stage j)) :
    AtLevels r M f (H.Z.B.stage a) (H.Z.B.stage b) := by
  constructor
  · intro u um ub v fv
    have rx := H.ranks u um
    have rb := (H.Z.B.memStage E.cod u).mp ub
    obtain ⟨i,ia,gi⟩ := E.onto _ rx rb
    have s := (H.Z.B.rankSub (H.Z.B.rankOrd u) u).mpr (fun _ e => e)
    refine (H.Z.B.stageFormula a v).mpr ⟨i,ia,?_⟩
    intro w l
    obtain ⟨z,zu,zm,fz⟩ := (C.law u um v fv w).mp l
    exact (ih i ia _ gi).1 z zm (s z zu) w fz
  intro v va
  obtain ⟨i,ia,sv⟩ := (H.Z.B.stageFormula a v).mp va
  obtain ⟨j,gj,_⟩ := E.total i ia
  obtain ⟨jx,jb⟩ := E.out i ia j gj
  let P := fun z => r z M ∧ ∃ w, r w v ∧ Reads r f z w
  have p : D1 r P := by
    intro Γ sc z h
    unfold P
    apply TypedPure.both (.mem h (par M))
    apply TypedPure.ex
    exact .both (.mem .top (par v)) (.reads (par f) (.wk h) .top)
  obtain ⟨A,h⟩ := H.Z.cut (H.Z.B.stage j) p
  obtain ⟨u,um,su,eq⟩ := H.copy j jx A (fun z e => ((h z).mp e).1)
  have ub := (H.Z.B.stageFormula b u).mpr ⟨j,jb,su⟩
  obtain ⟨y,fy,_⟩ := C.total u um
  have e : y = v := by
    apply H.Z.ext
    intro w
    rw [C.law u um y fy w]
    constructor
    · rintro ⟨z,zu,zm,fz⟩
      obtain ⟨_,_,w',wv,fw⟩ := (h z).mp ((eq z zm).mpr zu)
      exact C.same zm fw fz ▸ wv
    intro wv
    obtain ⟨z,zm,zj,fz⟩ := (ih i ia j gj).2 w (sv w wv)
    exact ⟨z,(eq z zm).mp ((h z).mpr ⟨zj,zm,w,wv,fz⟩),zm,fz⟩
  exact ⟨u,um,ub,e ▸ fy⟩

theorem levels (E : Curve r x t a g) :
    AtLevels r M f (H.Z.B.stage a) (H.Z.B.stage t) := by
  let P := fun i => ∀ j, Reads r g i j → ∀ V W, H.Z.B.stage i = V → H.Z.B.stage j = W →
    AtLevels r M f V W
  have p : D1 r P := by
    intro Γ sc i h
    unfold P
    apply TypedPure.all
    apply TypedPure.imp (.reads (par g) (.wk h) .top)
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (H.Z.B.stageDef (.wk (.wk (.wk h))) (.wk .top))
      (.imp (H.Z.B.stageDef (.wk (.wk .top)) .top) (levelsDef (.wk .top) .top))
  have step : ∀ i, r i a → (∀ j, r j i → r j a → P j) → P i := by
    rintro i ia prev j gj _ _ rfl rfl
    apply H.levelStep C (E.lower ia gj)
    exact fun m l n gn => prev m l (E.dom.1 i ia m l) n gn _ _ rfl rfl
  have h := H.Z.inductionOn a p step
  exact H.levelStep C E (fun i l j e => h i l j e _ _ rfl rfl)

end Geometry
#print axioms Geometry.levels
end LTF.HUGE.Standard.Collapse
