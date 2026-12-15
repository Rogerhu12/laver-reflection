import LTF.TOPQUOT.Probes

/-! Construct an exact operation graph from a two-sided test only
on numerical probes. No requirement is placed on other members. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Table.Operation
variable {D : Table M} {b : M} {f : M → M → M}

theorem ofProbes (L : Kit D.raw)
    (closed : ∀ i j, D.R i b → D.R j b → D.R (f i j) b)
    (respects : ∀ i j k l, D.R i b → D.R j b → D.E i k → D.E j l → D.E (f i j) (f k l))
    (graph : ∃ g, (∀ i j, D.R i b → D.R j b → ∃ a, D.R a g ∧ D.triple i j (f i j) a) ∧
      (∀ i j k a, D.R i b → D.R j b → D.R k b → D.triple i j k a → D.R a g →
        D.E k (f i j))) : D.Operation b f := by
  obtain ⟨g,yes,only⟩ := graph
  obtain ⟨u,row⟩ := D.probeSlice L.slices b (D.cls g)
  obtain ⟨v,rfl⟩ := D.rep u
  refine ⟨closed,respects,v,?_,?_⟩
  · intro i j hi hj
    obtain ⟨a,ha,p⟩ := yes i j hi hj
    exact ⟨a,(row (D.cls a)).mpr ⟨ha,D.probeAt.mpr ⟨i,j,_,hi,hj,closed i j hi hj,p⟩⟩,p⟩
  intro a ha
  obtain ⟨hit,test⟩ := (row (D.cls a)).mp ha
  obtain ⟨i,j,k,hi,hj,hk,p⟩ := D.probeAt.mp test
  exact ⟨i,j,hi,hj,D.tripleCongr p (only _ _ _ _ hi hj hk p hit)⟩

#print axioms ofProbes
end Table.Operation
end LTF.TOPQUOT
