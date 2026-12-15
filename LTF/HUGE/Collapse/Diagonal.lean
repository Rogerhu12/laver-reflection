import LTF.HUGE.Collapse.Graph
import LTF.HUGE.Set.Targets

/-! The completeness and normality hypotheses quantify over function sets.
To use a family of definable large events, choose one witnessing member of
the ultrafilter for each index. This gives a single admissible graph. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

structure Seed (r : X → X → Prop) (I U k t : X) : Prop where
  Z : Kit r
  index : ∀ x, r x I ↔ Sub r x t
  ultra : Ultra r I U
  complete : CompleteAt r I U k
  fine : Fine r I U t
  normal : Normal r I U t
  kord : Ordinal r k
  top : Ordinal r t
  low : r k t

namespace Seed
variable (S : Seed r I U k t)
include S

theorem F : Filter r I U := by
  obtain ⟨a,b,_,d,e⟩ := S.ultra
  refine ⟨a,fun h j => (b _ h).1 _ j,?_,?_,?_⟩
  · intro u h
    apply Classical.byContradiction
    exact fun n => (b _ h).2 (fun x m => n ⟨x,m⟩)
  · intro u v h j
    obtain ⟨w,m,n⟩ := d u h v j
    exact ⟨w,m,fun x => (n x).mp⟩
  · intro u h
    obtain ⟨v,m,n⟩ := e u h
    by_cases j : r u U
    · exact .inl j
    have l : r v U := Classical.byContradiction (fun w => j (n.mpr w))
    exact .inr ⟨v,l,fun x g => ((m x).mp g).2⟩

theorem sub (h : r x I) : Sub r x t := (S.index _).mp h

theorem point (h : r i t) : Large r U (fun x => r i x) := by
  obtain ⟨a,m,n⟩ := S.fine i h
  exact ⟨a,m,fun x e => ((n x).mp e).2⟩

theorem either {P : X → Prop} (d : D1 r P) :
    Large r U P ∨ Large r U (fun x => ¬ P x) :=
  S.F.alternative (S.Z.cut I d)

variable {P : X → X → Prop}

private theorem witnesses (p : D2 r P) (h : ∀ i, r i b → Large r U (P i)) :
    ∃ f, MapsTo r f b U ∧ ∀ i a, Reads r f i a → ∀ x, r x a → P i x := by
  let Q := fun i a => ∀ x, r x a → P i x
  have q : D2 r Q := by
    intro Γ sc i a u v
    unfold Q
    apply TypedPure.all
    exact .imp (.mem .top (.wk v)) (p (.wk u) .top)
  exact S.Z.select b U q h

theorem small (l : r b k) (p : D2 r P) (h : ∀ i, r i b → Large r U (P i)) :
    Large r U (fun x => ∀ i, r i b → P i x) := by
  obtain ⟨f,m,n⟩ := S.witnesses p h
  obtain ⟨a,g,w⟩ := S.complete b l f m
  refine ⟨a,g,fun x e i j => ?_⟩
  obtain ⟨c,y,z⟩ := ((w x).mp e).2 i j
  exact n i c y x z

theorem diag (p : D2 r P) (h : ∀ i, r i t → Large r U (P i)) :
    Large r U (fun x => ∀ i, r i x → P i x) := by
  obtain ⟨f,m,n⟩ := S.witnesses p h
  obtain ⟨a,g,w⟩ := S.normal f m
  refine ⟨a,g,fun x e i j => ?_⟩
  obtain ⟨c,y,z⟩ := ((w x).mp e).2 i j
  exact n i c y x z

theorem diag₂ {Q : X → X → X → Prop} (q : D3 r Q)
    (h : ∀ i, r i t → ∀ j, r j t → Large r U (Q i j)) :
    Large r U (fun x => ∀ i, r i x → ∀ j, r j x → Q i j x) := by
  apply S.diag
  · intro Γ sc i x u v
    apply TypedPure.all
    exact .imp (.mem .top (.wk v)) (q (.wk u) .top (.wk v))
  exact fun i m => S.diag (q.left i) (h i m)

theorem press (p : D2 r P) (h : Large r U (fun x => ∃ i, r i x ∧ P i x)) :
    ∃ i, r i t ∧ Large r U (P i) := by
  apply Classical.byContradiction
  intro n
  have d : D2 r (fun i x => ¬ P i x) := fun u v => .neg (p u v)
  have g := S.diag (P := fun i x => ¬ P i x) d (fun i m => (S.either (p.left i)).resolve_left (fun w => n ⟨i,m,w⟩))
  obtain ⟨x,_,⟨i,a,b⟩,e⟩ := (h.both g S.F).witness S.F
  exact e i a b

theorem initial (l : r b k) : Large r U (fun x => Sub r b x) :=
  S.small (P := r) l (fun i x => .mem i x)
    (fun i j => S.point (S.top.1 k S.low _ (S.kord.1 b l i j)))

theorem closed : Large r U (fun x => ∀ i, r i x → r i k → Sub r i x) := by
  let P := fun i x => r i k → Sub r i x
  have p : D2 r P := fun a b => .imp (.mem a (par k)) (pSub a b)
  apply S.diag p
  intro i _
  by_cases h : r i k
  · exact (S.initial h).mono (fun _ w _ => w)
  exact S.F.every (fun _ _ hi => False.elim (h hi))

end Seed
#print axioms Seed.small
#print axioms Seed.diag₂
#print axioms Seed.closed
end LTF.HUGE.Standard.Collapse
