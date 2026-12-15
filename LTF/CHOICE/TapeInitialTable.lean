import LTF.CHOICE.TapeInitialRule

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node Rule)
open LTF.H6.FiniteGraph (Maps)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (I : Initial r s i) (A : Base r) (B : Base s) {n F p x y V U t : X} {k : Nat}


include I A B
theorem upRules {S : X} (g : RulesAt r n V F S t)
    (all : ∀ f, MapsTo s f (i n) (i V) → ∃ u, i u = f) :
    RulesAt s (i n) (i V) (i F) (i S) (i t) := by
  refine ⟨rule I A B (fun a b => ⟨congrArg i,I.inject a b⟩) g.1,
    rule I A B I.edge g.2.1,?_,?_,?_⟩
  · rintro x p ⟨a,h⟩
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
    obtain ⟨w,rfl,k⟩ := tagDown I A B h
    exact (oldRead I).symm.trans ((g.2.2.1 u w ⟨m,k⟩).trans (not_congr (oldRead I)))
  · rintro x y p ⟨a,b,h⟩
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
    obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
    obtain ⟨w,rfl,k⟩ := nodeDown I A B h
    exact (oldRead I).symm.trans ((g.2.2.2.1 u v w ⟨m,l,k⟩).trans
      (imp_congr (oldRead I) (oldRead I)))
  rintro x y p ⟨a,b,h⟩
  obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp a
  obtain ⟨v,l,rfl⟩ := (initialTrace I _ _).mp b
  obtain ⟨w,rfl,k⟩ := nodeDown I A B h
  exact (oldRead I).symm.trans ((g.2.2.2.2 u v w ⟨m,l,k⟩).trans (values I all))

theorem upTable {S : X} {a : Y} (reg : Regular s a) (mn : s (i n) a)
    (src : i V = B.stage a) (g : FullTable r n V F S) :
    FullTable s (i n) (i V) (i F) (i S) := by
  have all : ∀ f, MapsTo s f (i n) (i V) → ∃ u, i u = f :=
    fun _ m => recover I B reg mn src m
  constructor
  · intro p h
    obtain ⟨u,m,rfl⟩ := (initialTrace I _ _).mp h
    obtain ⟨x,y,k,a,o⟩ := g.1 u m
    exact ⟨i x,i y,(I.edge _ _).mp k,assigned I a,I.pair_up o⟩
  intro f m
  obtain ⟨u,rfl⟩ := all f ((mapsTo_iff ..).mpr m)
  exact upRules I A B (g.2 u (pullMaps I m)) all

#print axioms upTable
end LTF.CHOICE.Through
