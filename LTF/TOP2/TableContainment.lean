import LTF.TOP2.InterfaceLocal
import LTF.TOP2.Quotient

/-!
# Obtaining the containment test from the subsets test

Use an actual singleton graph connecting the parameter to itself.
The parameter need not belong to the set being separated or to a
particular rank. Thus the entire separation sentence is recovered.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf subsetAt)
variable {α : Type} {r : α → α → Prop}

private theorem atGraph {θ : Nat → α} :
    Holds r θ subsets.body ↔
      ∃ j A, r j (θ 2) ∧ Entry r (θ 1) j A ∧ SubsetOf r (θ 0) A := by
  simp only [subsets,holds_ex,holds_conj,holds_mem,holds_entry,subsetAt,read_new,read_old,u₂]
  <;> rfl

theorem containment (rows : G.Rows r) (powers : B.Valid r (B.ZAx.sep subsets.body).form) :
    B.Valid r (B.ZAx.sep (B.EmbeddingFormula.subset (m := 2) 0 1).body).form := by
  apply Quotient.rawValidOfSlices (B.EmbeddingFormula.subset (m := 2) 0 1).body
  intro θ F
  let D := θ 1
  obtain ⟨p,pair⟩ := rows.op D D
  obtain ⟨H,graph⟩ := rows.two p p
  obtain ⟨I,indices⟩ := rows.two D D
  let σ := fun k : Nat => if k = 1 then H else I
  obtain ⟨A,row⟩ := separate (p := subsets.body) powers σ F
  refine ⟨A,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  apply (atGraph (r := r) (θ := setAt σ 0 x)).trans
  refine Iff.trans ?_ (subsetAt (r := r) (m := 2) (s := setAt θ 0 x) 0 1).symm
  change (∃ j Y, r j I ∧ Entry r H j Y ∧ SubsetOf r x Y) ↔ SubsetOf r x D
  constructor
  · rintro ⟨j,Y,_,⟨q,hq,e⟩,sub⟩
    have eq : q = p := ((graph q).mp hq).elim id id
    subst q
    have same := (G.op_unique (r := r) (x := j) (y := Y) (p := p) (a := D) (b := D) e pair).2
    exact same ▸ sub
  · exact fun sub => ⟨D,D,(indices D).mpr (.inl rfl),
      ⟨p,(graph p).mpr (.inl rfl),pair⟩,sub⟩

def reducedMatrices : List B.Fm :=
  [.neg (.mem 0 1),restrict.body,subsets.body,onGraph.body,StepCuts.entries.code.body]

theorem reducedMatrices_length : reducedMatrices.length = 5 := rfl

theorem Support.ofReduced (rows : G.Rows r) (extn : Update.SetExt r)
    (sep : ∀ p ∈ reducedMatrices, B.Valid r (B.ZAx.sep p).form) : Support r := by
  have diff := sep (.neg (.mem 0 1)) (.head _)
  have keep := sep restrict.body (.tail _ (.head _))
  have powers := sep subsets.body (.tail _ (.tail _ (.head _)))
  have diagonal := sep onGraph.body (.tail _ (.tail _ (.tail _ (.head _))))
  have step := sep StepCuts.entries.code.body (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact ⟨rows,extn,⟨diff,keep,containment rows powers,powers,diagonal⟩,step⟩

#print axioms containment
#print axioms reducedMatrices_length
#print axioms Support.ofReduced
end LTF.TOP2.RangeCut
