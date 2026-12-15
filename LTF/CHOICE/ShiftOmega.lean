import LTF.CHOICE.Scope
import LTF.CHOICE.RankEmbedding
import LTF.CHOICE.TapeOrdinals
import LTF.CHOICE.TapeRankInside

/-! Transfer of naturality here means membership in *every* inductive set
of the target. A rank segment need not already satisfy replacement. -/
namespace LTF.CHOICE
open G
namespace Collapse.TVMap
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {m : Γ → Δ} {u : Γ → X} {v : Δ → Y} (E : TVMap r s i)
include E

theorem inductiveTest (a : Term i m u v) :
    Aligned s i m (fun z => InductiveSet r (u z)) (fun z => InductiveSet s (v z)) := by
  unfold InductiveSet EmptyAt Next
  apply Aligned.both
  · apply E.ex
    apply Aligned.both (E.mem .top (.wk a))
    apply E.all
    have h := E.mem (m := more i (more i m)) (.top) (.wk .top)
    exact ⟨.neg h.typed,fun z k => not_congr (h.agree z k)⟩
  apply E.all
  apply Aligned.imp (E.mem .top (.wk a))
  apply E.ex
  apply Aligned.both (E.mem .top (.wk (.wk a)))
  apply E.all
  exact .iff' (E.mem .top (.wk .top))
    (.either (E.mem .top (.wk (.wk .top))) (E.eq .top (.wk (.wk .top))))

theorem subsetNatural (x : X) :
    (∀ z, r z x → Arithmetic.Natural r z) ↔
      ∀ z, s z (i x) → Arithmetic.Natural s z := by
  let p := fun _ : X => ∀ z, r z x → Arithmetic.Natural r z
  let q := fun _ : Y => ∀ z, s z (i x) → Arithmetic.Natural s z
  have t : Aligned s i i p q := by
    unfold p q Arithmetic.Natural
    apply E.all
    apply Aligned.imp (E.mem .top (.param x))
    apply E.all
    exact .imp (E.inductiveTest .top) (E.mem (.wk .top) .top)
  exact t.agree x (validImage i x)

end Collapse.TVMap

namespace RankEmbedding
open TOP3.Separator A.Model
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {D : TapeModel.Data M X r} {l t V W f : X} (E : RankEmbedding D l t V W f)

theorem inclusion {A : X} (cl : Closed r A) :
    Initial (Inside r A) r Subtype.val :=
  ⟨fun _ _ => Subtype.ext,fun _ _ => Iff.rfl,fun y z e => ⟨⟨z,cl _ y.property _ e⟩,rfl⟩⟩

theorem insideInductive {A : X} (cl : Closed r A) (a : Obj r A)
    (d : InductiveSet r a.val) : InductiveSet (Inside r A) a := by
  obtain ⟨⟨u,k,h⟩,n⟩ := d
  refine ⟨⟨⟨u,cl _ a.property _ k⟩,k,fun y => h y.val⟩,?_⟩
  intro x m
  obtain ⟨v,g,t⟩ := n x.val m
  exact ⟨⟨v,cl _ a.property _ g⟩,g,TapeModel.Data.nextInside _ _ t⟩

theorem mapsNatural (x : Obj r V) (h : Sub r x.val D.omega) :
    Sub r (E.move x).val D.omega := by
  have small : ∀ z, Inside r V z x → Arithmetic.Natural (Inside r V) z := by
    intro z m a d
    exact (D.isNumber _).mp (h _ m) a.val
      (Arithmetic.sendInductive (inclusion E.source.closed) d)
  have large := (E.map.subsetNatural x).mp small
  have k := E.tgt.1.1 l E.higher _ E.large
  let b : Obj r W := ⟨D.omega,D.ordinalBelow E.tgt.1 E.right k⟩
  intro y m
  exact large ⟨y,E.target.closed _ (E.move x).property _ m⟩ m b
    (insideInductive E.target.closed b D.inductiveOmega)

#print axioms mapsNatural
end RankEmbedding
end LTF.CHOICE
