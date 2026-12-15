import LTF.CHOICE.RichGround
import LTF.CHOICE.CodeSafe
import LTF.CHOICE.TapeJump

/-! For a given condition, choose the higher generic first. Its
restriction witnesses the lower forcing assertion. -/
namespace LTF.CHOICE.Syntax
open G A.Model DESCENT
variable {M X Y : Type} [Ops M] [IsPA M] {r : X → X → Prop} {w : World M Y}
  {B : Base r} {F : Base w.mem} {δ d x : X} {k m : X → Y} {R T : Predicate}

theorem lowOrdinal {P : Poset r} {H : P.Cond → Prop} (C : P.Context H)
    (lim : Limit r δ) (l : r P.base (B.stage δ)) (a : r d (B.stage δ))
    (strong : ∀ z, r z (B.stage δ) → Collapse.RegularOn r z δ)
    (ord : Ordinal C.mem (C.eval d)) : C.mem (C.eval d) (C.check B δ) := by
  have e := (C.smallForcing B lim l strong).1
  have h := (e _).mpr ⟨d,a,rfl⟩
  have g := ((C.base B).memStage (C.checkOrdinal B δ lim.1) _).mp h
  rwa [(C.base B).rankOrdinal ord] at g

theorem forceJump (w : World M Y) {F : Base w.mem}
    (S : Collapse.Step B F δ k m) (u : Universal regularCode R)
    (v : Universal (jumpCode R) T) (P : Poset r)
    (low : r P.base (B.stage δ) ∧ r P.graph (B.stage δ) ∧ r d (B.stage δ) ∧ r x (B.stage δ))
    (a : R r (three P.base P.graph d)) : Safe T r P.base P.graph d x δ := by
  apply safeOfDense B ⟨S.low,_,B.stageAt S.low.1,S.small⟩ low v
  intro p
  let Q := Collapse.oldOrder S.initial P
  have h : Collapse.Carries r w.mem k P Q := ⟨S.initial,rfl,rfl⟩
  obtain ⟨K,D,mk,rich⟩ := richThrough w F Q (h.send p)
  let C := h.context B.toSets D
  have t : Ready C.mem (C.eval d) := u.sound (P := P) (a := fun _ => d) a C
  have md := lowOrdinal C S.low low.1 low.2.2.1 S.small t.1.limit.1
  refine ⟨h.pre K,C,mk,jumpOfDense (C.base B) t md u ?_⟩
  intro U L A keys col pres q
  have law := (columnsIff (C.base B) (C.checkOrdinal B δ S.low.1)).mp col
  exact S.jumpAfter h C D rfl low.1 low.2.1 rich md t.1 t.2 keys law pres q

#print axioms forceJump
end LTF.CHOICE.Syntax
