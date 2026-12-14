import LTF.TOP2.BranchLeastWell

/-!
# Initial segments and internal naturals inside the top column

Membership, extensionality and the exclusion of falling sets are
only needed below W. A closed subset of a small ordinal is either
the entire ordinal or its first omitted element. Thus every limit
ordinal below W contains every internal natural.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph (InOmega)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W t P X Y k : α}

structure Local (r : α → α → Prop) (W : α) : Prop where
  rows : G.Rows r
  cuts : RangeCut.Five r
  rank : RankBound r W
  wf : G.W r W
  ext : ∀ X Y, r X W → r Y W → (∀ z, r z X ↔ r z Y) → X = Y

theorem localAt (rows : G.Rows r) (cuts : RangeCut.Five r)
    (big : Bound r t P) (extn : LocalExt r t P)
    (cut : B.Valid r (B.ZAx.sep avoid.body).form)
    (rank : RankBound r W) (last : Column r t t W) : Local r W := by
  have lower (x) (h : r x W) := (last x).mp h
  exact ⟨rows,cuts,rank,G.W.up (fun x hx => well big cut (lower x hx)),
    fun X Y hx hy => extn X Y (lower X hx P big) (lower Y hy P big)⟩

namespace Local
variable (loc : Local r W)
include loc

private theorem gap (hy : r Y W) (cl : G.Closed r Y) (out : ¬ SubsetOf r Y X) :
    ∃ z, r z Y ∧ ¬ r z X ∧ SubsetOf r z X := by
  obtain ⟨D,h⟩ := separate (p := .neg (.mem 0 1)) loc.cuts.difference (fun _ => X) Y
  have row (z) : r z D ↔ r z Y ∧ ¬ r z X := h z
  have ne : ∃ z, r z Y ∧ ¬ r z X := by
    apply Classical.byContradiction
    intro no
    exact out (fun z hz => Classical.byContradiction (fun miss => no ⟨z,hz,miss⟩))
  obtain ⟨z,yz,xz⟩ := ne
  apply Classical.byContradiction
  intro none
  apply (loc.wf.down (loc.rank.closed Y hy z yz) loc.rows)
  refine ⟨D,(row z).mpr ⟨yz,xz⟩,?_⟩
  intro a ha
  obtain ⟨ay,ax⟩ := (row a).mp ha
  apply Classical.byContradiction
  intro no
  exact none ⟨a,ay,ax,fun b ba =>
    Classical.byContradiction (fun e => no ⟨b,(row b).mpr ⟨cl a ay b ba,e⟩,ba⟩)⟩

theorem initial (hy : r Y W) (ord : G.Ordinal r Y)
    (cl : G.Closed r X) (sub : SubsetOf r X Y) : X = Y ∨ r X Y := by
  have hx := loc.rank.containSubset hy sub
  by_cases rev : SubsetOf r Y X
  · exact .inl (loc.ext X Y hx hy (fun z => ⟨sub z,rev z⟩))
  obtain ⟨z,zy,out,lower⟩ := loc.gap hy ord.1 rev
  have eq : X = z := by
    apply loc.ext X z hx (loc.rank.closed Y hy z zy)
    intro u
    refine ⟨fun h => ?_,lower u⟩
    rcases ord.2.2 u z (sub u h) zy with e|uz|zu
    · exact (out (e ▸ h)).elim
    · exact uz
    exact (out (cl u h z zu)).elim
  exact .inr (eq.symm ▸ zy)

theorem contains (hk : r k W) (lim : G.Limit r k) {x : α} (n : InOmega r x) :
    r x k := by
  apply naturalMember n
  · intro z hz
    have ne : ∃ i, r i k := Classical.byContradiction
      (fun no => lim.2.1 (fun i e => no ⟨i,e⟩))
    obtain ⟨i,hi⟩ := ne
    have empty : G.Closed r z := fun u hu => (hz u hu).elim
    rcases loc.initial (loc.rank.closed k hk i hi) (lim.1.down hi) empty
        (fun u hu => (hz u hu).elim) with e|a
    · exact e.symm ▸ hi
    exact lim.1.1 i hi z a
  intro i hi v step
  obtain ⟨j,hj,ij⟩ := lim.2.2 i hi
  have sub : SubsetOf r v j := by
    intro z hz
    rcases (step z).mp hz with h|e
    · exact (lim.1.down hj).1 i ij z h
    exact e.symm ▸ ij
  have closed : G.Closed r v := by
    intro z hz u uz
    apply (step u).mpr
    apply Or.inl
    rcases (step z).mp hz with h|e
    · exact (lim.1.down hi).1 z h u uz
    exact e ▸ uz
  rcases loc.initial (loc.rank.closed k hk j hj) (lim.1.down hj) closed sub with e|a
  · exact e.symm ▸ hj
  exact lim.1.1 j hj v a

end Local
#print axioms localAt
#print axioms Local.initial
#print axioms Local.contains
end LTF.TOP2.Branch.InductiveRank
