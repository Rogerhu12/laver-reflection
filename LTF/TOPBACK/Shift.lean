import LTF.TOPBACK.Above

/-! All transfer tests come from the same ambient action. The action
need not be represented as a set on the whole world. Only its graph
on the source segment is required. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}

variable {n : Nat} {h : X → X} {e : X}

def Carries (r : X → X → Prop) (h : X → X) :=
  ∀ (p : B.Fm) (θ : Nat → X), Holds r θ p ↔ Holds r (h ∘ θ) p

def GraphOf (r : X → X → Prop) (h : X → X) (e V : X) :=
  ∀ p, r p e ↔ ∃ x, r x V ∧ Pair r p x (h x)

def FullAt (r : X → X → Prop) (K : X) :=
  ∀ y, r y K → ∀ x, SubsetOf r x y → r x K

def fullTest (K : Fin n) : Scoped n :=
  univ (arr (mem (fresh n) (u K)) (univ (arr (subset (fresh (n+1)) (u (fresh n)))
    (mem (fresh (n+1)) (u₂ K)))))

theorem fullAt {θ : Nat → X} (K : Fin n) :
    Holds r θ (fullTest K).body ↔ FullAt r (θ K) := by
  simp only [fullTest,holds_univ,holds_arr,holds_mem,H6.Rank.subsetAt,u₂,read_old,read_new,
    FullAt]

namespace Carries
variable (s : Carries r h)
include s

theorem edge (a b : X) : r a b ↔ r (h a) (h b) :=
  s (.mem 0 1) (fun k => if k = 0 then a else b)

theorem subsetOf (a b : X) : SubsetOf r a b ↔ SubsetOf r (h a) (h b) := by
  have m := s (subset (m := 2) 0 1).body (fun k => if k = 0 then a else b)
  rw [H6.Rank.subsetAt,H6.Rank.subsetAt] at m
  exact m

theorem full (f : FullAt r K) : FullAt r (h K) := by
  have m := s (fullTest (n := 1) 0).body (fun _ => K)
  rw [fullAt,fullAt] at m
  exact m.mp f

theorem ord (x : X) : G.Ordinal r x ↔ G.Ordinal r (h x) := by
  have m := s (ordinal (m := 1) 0).body (fun _ => x)
  rw [Critical.holds_ordinal,Critical.holds_ordinal,
    Separator.ordinal_eq,Separator.ordinal_eq] at m
  exact m

theorem cut (c : Cut r K i) : Cut r (h K) (h i) := by
  have m := s (Separator.formula (m := 2) 0 1).body (fun k => if k = 0 then K else i)
  rw [Separator.read,Separator.read] at m
  exact m.mp c

theorem tests (W : X) : Staged.Tests r W h := by
  have all (p : B.Fm) : TOP2.TableShift.Carries r W h p := fun θ _ => (s p θ).mp
  refine ⟨⟨all _,all _,all _,all _⟩,all _,?_⟩
  intro a b c _ _ _
  have m := s (entry (m := 3) 0 1 2).body
    (fun k => if k = 0 then a else if k = 1 then b else c)
  rw [holds_entry,holds_entry] at m
  exact m

end Carries

namespace GraphOf
variable (graph : GraphOf r h e V)
include graph

theorem exactValue (en : Entry r e x y) : r x V ∧ y = h x := by
  obtain ⟨p,hp,pair⟩ := en
  obtain ⟨z,hz,q⟩ := (graph p).mp hp
  obtain ⟨rfl,eq⟩ := G.op_unique (r := r) (x := x) (y := y)
    (p := p) (a := z) (b := h z) pair q
  exact ⟨hz,eq⟩

theorem act (g : House r) (x : X) (hx : r x V) : Entry r e x (h x) := by
  obtain ⟨p,hp⟩ := g.pairs x (h x)
  exact ⟨p,(graph p).mpr ⟨x,hx,hp⟩,hp⟩

theorem maps (g : House r) (s : Carries r h) (image : h V = W) :
    H6.FiniteGraph.Maps r e V W := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,hx,q⟩ := (graph p).mp hp
    exact ⟨x,h x,hx,q⟩
  · intro x hx
    exact ⟨h x,graph.act g x hx,fun y en => (graph.exactValue en).2.symm⟩
  intro x y en
  obtain ⟨hx,eq⟩ := graph.exactValue en
  rw [eq,← image]
  exact (s.edge _ _).mp hx

theorem data (g : House r) (s : Carries r h) (image : h V = W) :
    Staged.Data r V W e :=
  ⟨fun {_ _} => g.ext _ _,g.cut,g.min,g.pairs,h,s.tests W,graph.act g,image⟩

end GraphOf

#print axioms GraphOf.maps
#print axioms GraphOf.data
end LTF.TOPBACK
