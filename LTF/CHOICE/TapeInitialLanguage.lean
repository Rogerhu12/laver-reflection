import LTF.CHOICE.TapeInitialSyntax
import LTF.CHOICE.CollapseOld

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node Rule)
open LTF.H6.FiniteGraph (Maps)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (I : Initial r s i) (A : Base r) (B : Base s) {n F p x y V U t : X} {k : Nat}


include I A B
theorem upGenerated (g : Generated r n F) : Generated s (i n) (i F) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y p ⟨a,b,h⟩
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
    obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
    rcases h with h|h
    · obtain ⟨w,rfl,k⟩ := nodeDown I A B h
      exact (I.edge _ _).mp (g.1 _ _ _ ⟨m,l,.inl k⟩)
    obtain ⟨w,rfl,k⟩ := nodeDown I A B h
    exact (I.edge _ _).mp (g.1 _ _ _ ⟨m,l,.inr k⟩)
  · rintro x p ⟨a,h⟩
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
    obtain ⟨w,rfl,k⟩ := tagDown I A B h
    exact (I.edge _ _).mp (g.2.1 _ _ ⟨m,k⟩)
  · rintro x y p ⟨a,b,h⟩
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
    obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
    obtain ⟨w,rfl,k⟩ := nodeDown I A B h
    exact (I.edge _ _).mp (g.2.2.1 _ _ _ ⟨m,l,k⟩)
  rintro x y p ⟨a,b,h⟩
  obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
  obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
  obtain ⟨w,rfl,k⟩ := nodeDown I A B h
  exact (I.edge _ _).mp (g.2.2.2 _ _ _ ⟨m,l,k⟩)

theorem downLanguage (g : Language s (i n) (i F)) : Language r n F :=
  ⟨downGenerated I g.1,fun U q x m =>
    (I.edge _ _).mpr (g.2 (i U) (upGenerated I A B q) _ ((I.edge _ _).mp m))⟩

#print axioms downLanguage
end LTF.CHOICE.Through
