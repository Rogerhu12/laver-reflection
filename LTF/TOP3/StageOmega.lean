import LTF.TOP3.StageLocal

/-!
# The natural-number set from a limit ordinal

No externally indexed sequence is used. The ordinal cut is closed
under each successor, so the literal natural-number test selects
a set there. A second separation and that same test give transitivity.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.TOP2 (separate)
variable {α : Type} {r : α → α → Prop} {l U : α}

def Omega (r : α → α → Prop) (w : α) :=
  G.Ordinal r w ∧ ∀ x, r x w ↔ InOmega r x

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r) (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)

include cuts reg extn in
theorem limitContainsAt (limit : G.Limit r l) {x : α} (n : InOmega r x) :
    r x l := by
  apply (Critical.natural x).mp n l
  · intro z hz
    have nonempty : ∃ i, r i l := by
      apply Classical.byContradiction
      exact fun no => limit.2.1 (fun i e => no ⟨i,e⟩)
    obtain ⟨i,hi⟩ := nonempty
    have cl : G.Closed r z := fun u e => (hz u e).elim
    rcases initialAt cuts reg extn cl (limit.1.down hi) (fun u e => (hz u e).elim) with eq|a
    · exact eq.symm ▸ hi
    · exact limit.1.1 i hi z a
  · intro i hi v step
    obtain ⟨j,hj,ij⟩ := limit.2.2 i hi
    have inside : H6.Rank.SubsetOf r v j := by
      intro z hz
      rcases (step z).mp hz with h|h
      · exact (limit.1.down hj).1 i ij z h
      · exact h.symm ▸ ij
    have cl : G.Closed r v := by
      intro z hz y yz
      apply (step y).mpr
      apply Or.inl
      rcases (step z).mp hz with h|h
      · exact (limit.1.down hi).1 z h y yz
      · exact h ▸ yz
    rcases initialAt cuts reg extn cl (limit.1.down hj) inside with eq|a
    · exact eq.symm ▸ hj
    · exact limit.1.1 j hj v a

include sep reg extn in
theorem limitContains (limit : G.Limit r l) {x : α} (n : InOmega r x) :
    r x l :=
  limitContainsAt (Cuts.ofAll sep) reg extn limit n

include cuts reg extn in
theorem fromLimitAt (limit : G.Limit r l) : ∃ w, Omega r w := by
  obtain ⟨w,f⟩ := separate (p := (natural (m := 1) 0).body) (cuts .numbers) (fun _ => l) l
  have cut (x) : r x w ↔ r x l ∧ InOmega r x := (f x).trans
    (and_congr Iff.rfl (holds_natural (m := 1) (s := setAt (fun _ => l) 0 x) 0))
  have row (x) : r x w ↔ InOmega r x := (cut x).trans
    ⟨And.right,fun n => ⟨limitContainsAt cuts reg extn limit n,n⟩⟩
  obtain ⟨D,g⟩ := separate (p := (B.EmbeddingFormula.subset (m := 2) 0 1).body) (cuts .contained)
    (fun _ => w) w
  have small (x) : r x D ↔ r x w ∧ H6.Rank.SubsetOf r x w := (g x).trans
    (and_congr Iff.rfl (H6.Rank.subsetAt (m := 2) (s := setAt (fun _ => w) 0 x) 0 1))
  have all (x) (h : r x w) : r x D := by
    apply (Critical.natural x).mp ((row x).mp h) D
    · intro z empty
      exact (small z).mpr ⟨(row z).mpr ((Critical.natural z).mpr
        (fun _ b _ => b z empty)),fun u e => (empty u e).elim⟩
    · intro i hi v step
      obtain ⟨iw,sub⟩ := (small i).mp hi
      refine (small v).mpr ⟨(row v).mpr ((Critical.natural v).mpr ?_),?_⟩
      · intro s b k
        exact k i ((Critical.natural i).mp ((row i).mp iw) s b k) v step
      · intro y hy
        rcases (step y).mp hy with e|e
        · exact sub _ e
        · exact e.symm ▸ iw
  refine ⟨w,⟨?_,?_,?_⟩,row⟩
  · exact fun x hx => ((small x).mp (all x hx)).2
  · exact fun x hx => limit.1.2.1 x ((cut x).mp hx).1
  · exact fun x y hx hy => limit.1.2.2 x y ((cut x).mp hx).1 ((cut y).mp hy).1

include sep reg extn in
theorem fromLimit (limit : G.Limit r l) : ∃ w, Omega r w :=
  fromLimitAt (Cuts.ofAll sep) reg extn limit

#print axioms fromLimit
end LTF.TOP3.Stage
