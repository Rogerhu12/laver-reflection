import LTF.HUGE.Collapse.Catalogue

/-! Coordinatewise diagonalization. Any definable test holding almost
everywhere for each fixed element holds almost everywhere simultaneously
for every element in the coordinate hull. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L : X} (S : Seed r I U k t) (C : Catalogue r t L)
include S C

theorem inside (h : r z (C.Z.B.stage t)) : Large r U (fun x => Hull r L x z) := by
  obtain ⟨i,j,l,m,e⟩ := C.find h
  exact ((S.point l).both (S.point m) S.F).mono (fun _ v => ⟨i,j,v.1,v.2,e⟩)

theorem simultaneous {P : X → X → Prop} (p : D2 r P)
    (h : ∀ z, r z (C.Z.B.stage t) → Large r U (P z)) :
    Large r U (fun x => ∀ z, Hull r L x z → P z x) := by
  let Q := fun i j x => ∀ z, Indexed r L i j z → P z x
  have q : D3 r Q := by
    intro Γ sc i j x u v w
    unfold Q
    apply TypedPure.all
    exact .imp (indexedDef (.wk u) (.wk v) .top) (p .top (.wk w))
  have d : ∀ i, r i t → ∀ j, r j t → Large r U (Q i j) := by
    intro i l j _
    by_cases g : ∃ z, Indexed r L i j z
    · obtain ⟨z,e⟩ := g
      exact (h z (C.indexValue l e)).mono (fun _ u _ v => C.atMost l e v ▸ u)
    exact S.F.every (fun _ _ z e => False.elim (g ⟨z,e⟩))
  apply (S.diag₂ q d).mono
  rintro x g z ⟨i,j,l,m,n⟩
  exact g i l j m z n

theorem simultaneous₂ {P : X → X → X → Prop} (p : D3 r P)
    (h : ∀ y, r y (C.Z.B.stage t) → ∀ z, r z (C.Z.B.stage t) → Large r U (P y z)) :
    Large r U (fun x => ∀ y, Hull r L x y → ∀ z, Hull r L x z → P y z x) := by
  let Q := fun y x => ∀ z, Hull r L x z → P y z x
  have q : D2 r Q := by
    intro Γ sc y x u v
    unfold Q
    apply TypedPure.all
    exact .imp (hullDef (.wk v) .top) (p (.wk u) .top (.wk v))
  exact simultaneous S C q (fun y e => simultaneous S C (p.left y) (h y e))

theorem simultaneous₃ {P : X → X → X → X → Prop} (p : D4 r P)
    (h : ∀ a, r a (C.Z.B.stage t) → ∀ y, r y (C.Z.B.stage t) →
      ∀ z, r z (C.Z.B.stage t) → Large r U (P a y z)) :
    Large r U (fun x => ∀ a, Hull r L x a → ∀ y, Hull r L x y →
      ∀ z, Hull r L x z → P a y z x) := by
  let Q := fun a y x => ∀ z, Hull r L x z → P a y z x
  have q : D3 r Q := by
    intro Γ sc a y x w u v
    unfold Q
    apply TypedPure.all
    exact .imp (hullDef (.wk v) .top) (p (.wk w) (.wk u) .top (.wk v))
  apply simultaneous₂ S C q
  intro a m y e
  have d : D2 r (P a y) := fun u v => p (par a) (par y) u v
  exact simultaneous S C d (h a m y e)

theorem ordinalTrace :
    Large r U (fun x => ∀ i, r i t → (r i x ↔ Hull r L x i)) := by
  have d : D2 r (fun i x => Hull r L x i) := fun i x => hullDef x i
  have e := S.diag (P := fun i x => Hull r L x i) d (fun _ m => inside S C (C.ordinal m))
  have q : D2 r (fun i x => r i t → r i x) := fun i x => .imp (.mem i (par t)) (.mem i x)
  have g : ∀ i, r i (C.Z.B.stage t) → Large r U (fun x => r i t → r i x) := by
    intro i _
    by_cases m : r i t
    · exact (S.point m).mono (fun _ u _ => u)
    exact S.F.every (fun _ _ w => False.elim (m w))
  exact (e.both (simultaneous S C (P := fun i x => r i t → r i x) q g) S.F).mono
    (fun _ h i m => ⟨h.1 i,fun a => h.2 i a m⟩)

theorem rankTrace :
    Large r U (fun x => ∀ z, Hull r L x z → r (C.Z.B.rank z) x) := by
  let P := fun z x => ∃ i, C.Z.B.rank z = i ∧ r i x
  have d : D2 r P := by
    intro Γ sc z x u v
    unfold P
    apply TypedPure.ex
    exact .both (C.Z.B.rankDef (.wk u) .top) (.mem .top (.wk v))
  have g : ∀ z, r z (C.Z.B.stage t) → Large r U (P z) := by
    intro z m
    exact (S.point ((C.Z.B.memStage C.lim.1 z).mp m)).mono (fun _ u => ⟨_,rfl,u⟩)
  apply (simultaneous S C d g).mono
  intro x h z m
  obtain ⟨_,rfl,w⟩ := h z m
  exact w

#print axioms simultaneous
#print axioms rankTrace
end LTF.HUGE.Standard.Collapse
