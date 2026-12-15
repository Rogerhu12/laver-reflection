import LTF.TOPBACK.Ranks
import LTF.TOP3.Assembly

/-! The moved ordinal prevents the ordinal cut from being omega.
We obtain the required omega object by ordinary separation inside
that cut, using the same graph that transports the two tables. -/
namespace LTF.TOPBACK
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf Stage Rule)
open LTF.TOP3
open LTF.TOP3.Separator (Cut)
variable {X : Type} {r : X → X → Prop} {V W l t i j x y a b D H K : X}


namespace House
variable (g : House r)
include g

theorem contains (h : G.Limit r l) (nat : InOmega r x) : r x l := by
  apply TOP2.naturalMember nat
  · intro z empty
    have ne : ∃ i, r i l :=
      Classical.byContradiction (fun no => h.2.1 (fun i hi => no ⟨i,hi⟩))
    obtain ⟨i,hi⟩ := ne
    have cl : G.Closed r z := fun y hy => (empty y hy).elim
    rcases g.initial (h.1.down hi) cl (fun y hy => (empty y hy).elim) with e | zi
    · exact e.symm ▸ hi
    exact h.1.1 i hi z zi
  intro i hi j s
  obtain ⟨k,hk,ik⟩ := h.2.2 i hi
  have sub : SubsetOf r j k := by
    intro x hx
    rcases (s x).mp hx with q|rfl
    · exact (h.1.down hk).1 i ik x q
    exact ik
  rcases g.initial (h.1.down hk) (closedSucc (h.1.2.1 i hi) s) sub with e|jk
  · exact e.symm ▸ hk
  exact h.1.1 k hk j jk

theorem above (h : G.Limit r l) (small : r a l) (big : ¬ InOmega r a) :
    ∃ w, r w l ∧ ∀ x, r x w ↔ InOmega r x := by
  obtain ⟨w,row⟩ := g.slice (natural (m := 1) 0).body (fun _ => l) (P := InOmega r)
    (fun z => holds_natural (r := r) (s := setAt (fun _ => l) 0 z) (m := 1) 0) l
  have members (x) : r x w ↔ InOmega r x :=
    (row x).trans ⟨And.right,fun n => ⟨g.contains h n,n⟩⟩
  obtain ⟨s,test⟩ := g.slice (subset (m := 2) 0 1).body (fun _ => w)
    (P := fun x => SubsetOf r x w)
    (fun z => H6.Rank.subsetAt (r := r) (s := setAt (fun _ => w) 0 z) (m := 2) 0 1) w
  have all (x : X) (hx : r x w) : r x s := by
    apply TOP2.naturalMember ((members x).mp hx)
    · intro z empty
      refine (test z).mpr ⟨(members z).mpr ((Critical.natural z).mpr ?_),?_⟩
      · exact fun _ start _ => start z empty
      exact fun y hy => (empty y hy).elim
    intro i hi j step
    obtain ⟨iw,sub⟩ := (test i).mp hi
    refine (test j).mpr ⟨(members j).mpr ((Critical.natural j).mpr ?_),?_⟩
    · exact fun _ start next => next i
        ((Critical.natural i).mp ((members i).mp iw) _ start next) j step
    intro y hy
    rcases (step y).mp hy with q|rfl
    · exact sub y q
    exact iw
  have cl : G.Closed r w := fun x hx => ((test x).mp (all x hx)).2
  rcases g.initial h.1 cl (fun x hx => ((row x).mp hx).1) with e|wl
  · exact (big ((members a).mp (e.symm ▸ small))).elim
  exact ⟨w,wl,members⟩

theorem movedAbove {e : X} (h : G.Limit r l) (src : Stage r l V) (cl : G.Closed r W)
    (inside : r V W) (maps : H6.FiniteGraph.Maps r e V W)
    (move : Staged.Action r V W e) (av : r a V) (al : r a l) (out : ¬ Entry r e a a) :
    ∃ w, r w l ∧ ∀ x, r x w ↔ InOmega r x := by
  apply g.above h al
  intro nat
  obtain ⟨f,tests,act,_⟩ := move
  have fixed := TOP2.TableShift.fixedWidth tests.table (fun {_ _} => g.ext _ _)
    (TOP2.rankBound h src) (cl V inside) maps act (g.cut _) nat
  have edge := act a av
  rw [fixed.1] at edge
  exact out edge

end House

#print axioms House.movedAbove
end LTF.TOPBACK
