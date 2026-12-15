import LTF.TOPBACK.Shift

/-! A moving elementary segment yields a genuine least moved ordinal.
Separate only within its ordinal cut. The cut itself is used if the
separated set is empty. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}

variable {h : X → X} {e : X}

theorem House.firstIn (g : House r) (a : X) (closed : G.Closed r a) (moved : ¬ Entry r e a a) :
    ∃ b, (r b a ∨ b = a) ∧ ¬ Entry r e b b ∧ ∀ x, r x b → Entry r e x x := by
  obtain ⟨d,row⟩ := g.slice (.neg (entry (m := 2) 1 0 0).body)
    (fun _ => e) (P := fun x => ¬ Entry r e x x)
    (fun z => not_congr (holds_entry (r := r) (s := setAt (fun _ => e) 0 z)
      (m := 2) 1 0 0)) a
  by_cases hit : ∃ x, r x d
  · obtain ⟨b,hb,first⟩ := g.min d hit
    obtain ⟨ba,out⟩ := (row b).mp hb
    refine ⟨b,.inl ba,out,fun x hx => ?_⟩
    exact Classical.byContradiction
      (fun bad => first x hx ((row x).mpr ⟨closed b ba x hx,bad⟩))
  refine ⟨a,.inr rfl,moved,fun x hx => ?_⟩
  exact Classical.byContradiction (fun bad => hit ⟨x,(row x).mpr ⟨hx,bad⟩⟩)

theorem Zone.first (p : Zone r K) (g : House r) (src : Zone r V)
    (s : Carries r h) (graph : GraphOf r h e V) (old : r K V) (moved : r K (h K))
    (cut : Cut r V l) :
    ∃ a, Critical.First r l e a ∧ G.Ordinal r a ∧ SubsetOf r a K := by
  obtain ⟨i,c⟩ := g.ordinals K
  have oi := p.ordinal g c
  have low : SubsetOf r i K := fun x hx => ((c x).mp hx).1
  have small : r i (h K) := s.full (K := K) p.full K moved i low
  have rise := (s.cut c i).mpr ⟨small,oi⟩
  have out : ¬ Entry r e i i := by
    intro hit
    have eq := (graph.exactValue hit).2
    rw [← eq] at rise
    exact g.ir i rise
  obtain ⟨a,le,miss,fixed⟩ := g.firstIn i oi.1 out
  have oa : G.Ordinal r a := le.elim (fun e => oi.down e) (fun e => e.symm ▸ oi)
  have sub : SubsetOf r a K := by
    intro x hx
    apply low
    rcases le with e|rfl
    · exact oi.1 a e x hx
    exact hx
  have av := src.full _ old _ sub
  exact ⟨a,⟨(cut a).mpr ⟨av,oa⟩,(Separator.ordinal_eq a).mpr oa,miss,fixed⟩,oa,sub⟩

#print axioms Zone.first
end LTF.TOPBACK
