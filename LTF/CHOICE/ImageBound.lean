import LTF.CHOICE.Scope
import LTF.CHOICE.FixedRank

namespace LTF.CHOICE
open G
namespace Collapse.TVMap
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {m : Γ → Δ} {a b : Γ → X} {u v : Δ → Y} (E : TVMap r s i)
include E

theorem rangeBound (g : Term i m a u) (d : Term i m b v) :
    Aligned s i m
      (fun t => ∃ c, r c (b t) ∧ ∀ x y, Reads r (a t) x y → r y c)
      (fun t => ∃ c, s c (v t) ∧ ∀ x y, Reads s (u t) x y → s y c) := by
  apply E.ex
  apply Aligned.both (E.mem .top (.wk d))
  apply E.all
  apply E.all
  exact .imp (E.reads (.wk (.wk (.wk g))) (.wk .top) .top)
    (E.mem .top (.wk (.wk .top)))

theorem regularTest (x : Term i m a u) (d : Term i m b v) :
    Aligned s i m (fun z => RegularOn r (a z) (b z))
      (fun z => RegularOn s (u z) (v z)) := by
  unfold RegularOn
  apply E.all
  exact .imp (E.maps .top (.wk x) (.wk d)) (E.rangeBound .top (.wk d))

theorem boundedAt (g d : X) :
    (∃ c, r c d ∧ ∀ x y, Reads r g x y → r y c) ↔
      ∃ c, s c (i d) ∧ ∀ x y, Reads s (i g) x y → s y c :=
  (E.rangeBound (m := i) (.param g) (.param d)).agree g (validImage i g)

theorem regularAbove (V d : X) :
    (∀ x, r x V → RegularOn r x d) ↔ ∀ x, s x (i V) → RegularOn s x (i d) := by
  have h : Aligned s i i (fun _ => ∀ x, r x V → RegularOn r x d)
      (fun _ => ∀ x, s x (i V) → RegularOn s x (i d)) := by
    apply E.all
    exact .imp (E.mem .top (.param V)) (E.regularTest .top (.param d))
  exact h.agree d (validImage i d)

end Collapse.TVMap

namespace RankEmbedding
open TOP3.Separator TOP2.RangeCut.Transitive
variable {X : Type} {r : X → X → Prop} {A l : X}

theorem boundInside (cl : Closed r A) (g d : Obj r A) :
    (∃ c, Inside r A c d ∧ ∀ x y, Reads (Inside r A) g x y → Inside r A y c) ↔
      ∃ c, r c d.val ∧ ∀ x y, Reads r g.val x y → r y c := by
  constructor
  · rintro ⟨c,m,k⟩
    refine ⟨c.val,m,?_⟩
    intro x y t
    obtain ⟨u,v⟩ := TapeModel.Data.readsBelow cl (f := g) t
    exact k ⟨x,u⟩ ⟨y,v⟩ ((inside_entry cl g _ _).mpr t)
  rintro ⟨c,m,k⟩
  exact ⟨⟨c,cl _ d.property _ m⟩,m,fun x y t => k _ _ ((inside_entry cl g x y).mp t)⟩

theorem regularInside (lim : Limit r l) (stage : RankStage r l A) (x d : Obj r A) :
    Collapse.RegularOn (Inside r A) x d ↔ Collapse.RegularOn r x.val d.val := by
  have h := Scheme.stageIff.mpr stage
  have cl := (TOP2.rankBound lim h).closed
  constructor
  · intro p g k
    have maps := (TOP2.mapsTo_iff ..).mp k
    let z : Obj r A := ⟨g,TOP2.assignmentsInStage lim h x.property d.property maps⟩
    exact (boundInside cl z d).mp (p z
      ((TOP2.mapsTo_iff ..).mpr ((inside_maps cl z x d).mpr maps)))
  intro p g k
  exact (boundInside cl g d).mpr (p g.val ((TOP2.mapsTo_iff ..).mpr
    ((inside_maps cl g x d).mp ((TOP2.mapsTo_iff ..).mp k))))

#print axioms regularInside
end RankEmbedding
end LTF.CHOICE
