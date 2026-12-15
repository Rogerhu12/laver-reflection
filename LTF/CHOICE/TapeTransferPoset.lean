import LTF.CHOICE.Scope
import LTF.CHOICE.TapeTransferCondition

namespace LTF.CHOICE.Collapse.TVMap
open G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {a b c d : Γ → X} {u v w t : Δ → Y}
  (E : TVMap r s i)
include E

theorem imageOrder {P : LTF.CHOICE.Poset r} {l K L : X} (h : Presents r l K L P) :
    ∀ x y, s x (i P.base) → s y (i P.base) →
      (Reads s (i P.graph) x y ↔ G.Sub s y x) := by
  let Test := fun {Z : Type} (e : Z → Z → Prop) (B F : Z) =>
    ∀ x y, e x B → e y B → (Reads e F x y ↔ G.Sub e y x)
  have a : Aligned s i i (fun _ => Test r P.base P.graph)
      (fun _ => Test s (i P.base) (i P.graph)) := by
    unfold Test
    apply E.all
    apply E.all
    apply Aligned.imp (E.mem (.wk .top) (.param P.base))
    apply Aligned.imp (E.mem .top (.param P.base))
    exact .iff' (E.reads (.param P.graph) (.wk .top) .top) (E.subsetAt .top (.wk .top))
  exact (a.agree l (validImage i l)).mp
    (fun x y u v => h.order ⟨x,u⟩ ⟨y,v⟩)

theorem posetImage {P : LTF.CHOICE.Poset r} {l K L : X} (h : Presents r l K L P) :
    ∃ Q : LTF.CHOICE.Poset s, i P.base = Q.base ∧ i P.graph = Q.graph ∧
      Presents s (i l) (i K) (i L) Q := by
  have eq := E.imageOrder h
  let Q : LTF.CHOICE.Poset s := {
    base := i P.base
    graph := i P.graph
    refl := fun x m => (eq x x m m).mpr fun _ a => a
    trans := fun {x y z} a b c g k => (eq x z a c).mpr
      fun t e => (eq x y a b).mp g t ((eq y z b c).mp k t e) }
  exact ⟨Q,rfl,rfl,E.conditions h,fun p q => eq _ _ p.property q.property⟩

end LTF.CHOICE.Collapse.TVMap

namespace LTF.CHOICE.Collapse
open G
variable {X : Type} {r : X → X → Prop} {d δ K L T : X} {P : LTF.CHOICE.Poset r}

theorem Presents.changeValues (h : Presents r d K L P) (B : Base r) (keys : Product r d δ K)
    (left : ColumnValues B d δ L) (right : ColumnValues B d δ T) : Presents r d K T P := by
  have same (x y : X) (m : r x K) : Reads r L x y ↔ Reads r T x y := by
    obtain ⟨i,b,u,v,g⟩ := (keys x).mp m
    exact (left b v i x u g y).trans (right b v i x u g y).symm
  refine ⟨?_,h.order⟩
  intro t
  apply (h.carrier t).trans
  constructor
  · intro a
    refine ⟨?_,a.one,a.small⟩
    intro p m
    obtain ⟨x,y,l,w,k⟩ := a.typed p m
    exact ⟨x,y,l,(same x y l).mp w,k⟩
  intro a
  refine ⟨?_,a.one,a.small⟩
  intro p m
  obtain ⟨x,y,l,w,k⟩ := a.typed p m
  exact ⟨x,y,l,(same x y l).mpr w,k⟩

#print axioms TVMap.posetImage
end LTF.CHOICE.Collapse
