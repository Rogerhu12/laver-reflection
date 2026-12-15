import LTF.RULES.KeyTruthBase

/-! A negative key leaf excludes every positive source with that key.
Universal leaves descend at one actual counterexample update on both
sides, using a smaller structural measure. -/
namespace LTF.RULES.KeyTruth
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open Key (Graph Inside)
variable {M : Type} [Ops M] [IsPA M]
variable {h r u E e a d i : M}

private theorem allNegative
    (smaller : ∀ q, lt q r → Sound h q)
    (family : Key.Family u r (atom 4 i a))
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (graph : Graph u e (atom 4 i a) d)
    (negative : SelfInner.Negative (names h) (chart selector) (atom 4 i a) e) :
    ¬ Truth h u E d := by
  intro trueKey
  have leaf : Free.Leaf (atom 4 i a) := ⟨i,a,.inr (.inr rfl)⟩
  obtain ⟨b,f,wb,af,sf,other,positive⟩ :=
    (truthLeaf (Key.leaf graph leaf)).mp trueKey
  obtain ⟨v,key,rfl,adds,body⟩ := graph.all
  obtain ⟨b,v',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun j => (adds' j).trans (adds j).symm)
  obtain ⟨wa,rank,measure,rankLow⟩ := family
  obtain ⟨rank',measure'⟩ := Norm.total (num 0) (atom 4 i b) u
  have ranks := Key.measureCoincide wa graph other measure measure'
  rw [← ranks] at measure'
  have wbody := NormImages.wfAll wa
  have wother := NormImages.wfAll wb
  obtain ⟨x,domain,_,e',change,bodyNegative⟩ :=
    SelfInner.counterChange admitted negative
  obtain ⟨f',otherChange⟩ := Assignment.replaceName i x f
  obtain ⟨E',baseChange⟩ := Assignment.replaceName i x E
  have bodyPositive := SelfInner.instantiate af positive domain otherChange
  obtain ⟨leftKey,leftGraph⟩ := Key.total e' a u
  obtain ⟨rightKey,rightGraph⟩ := Key.total f' b u
  have sameKey := Key.release wbody adds change otherChange body moved leftGraph rightGraph
  obtain ⟨leftRank,leftMeasure⟩ := Norm.total (num 0) a u
  obtain ⟨rightRank,rightMeasure⟩ := Norm.total (num 0) b u
  have leftLow : lt leftRank r :=
    lt_of_lt_of_le (Key.bodySmaller wbody measure leftMeasure) rankLow
  have rightLow : lt rightRank r :=
    lt_of_lt_of_le (Key.bodySmaller wother measure' rightMeasure) rankLow
  have no := (smaller leftRank leftLow u E' e' a leftKey wbody leftMeasure
    (Assignment.preserves admitted domain change)
    (insideUpdated same baseChange change) leftGraph).2 bodyNegative
  have yes := (smaller rightRank rightLow u E' f' b rightKey wother rightMeasure
    (Assignment.preserves af domain otherChange)
    (insideUpdated sf baseChange otherChange) rightGraph).1 bodyPositive
  rw [sameKey] at no
  exact no yes

theorem negativeLeaf
    (smaller : ∀ q, lt q r → Sound h q)
    (family : Key.Family u r a)
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (graph : Graph u e a d) (leaf : Free.Leaf a)
    (negative : SelfInner.Negative (names h) (chart selector) a e) :
    ¬ Truth h u E d := by
  obtain ⟨i,j,kind⟩ := leaf
  rcases kind with rfl | rfl | rfl
  · intro trueKey
    obtain ⟨b,f,_,af,sf,other,positive⟩ :=
      (truthLeaf (Key.leaf graph ⟨i,j,.inl rfl⟩)).mp trueKey
    obtain ⟨k,l,rfl,ki,kj⟩ := graph.eq
    obtain ⟨m,n,rfl,km,kn⟩ := other.outputEq
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
    have compared : Inside u e f := insideTrans same.symm sf
    have fx := (Key.Index.reads compared ki km x).mp hx
    have fy := (Key.Index.reads compared kj kn y).mp hy
    exact ((equality admitted hx hy).2.mp negative)
      ((equality af fx fy).1.mp positive)
  · intro trueKey
    obtain ⟨b,f,_,af,sf,other,positive⟩ :=
      (truthLeaf (Key.leaf graph ⟨i,j,.inr (.inl rfl)⟩)).mp trueKey
    obtain ⟨k,l,rfl,ki,kj⟩ := graph.mem
    obtain ⟨m,n,rfl,km,kn⟩ := other.outputMem
    obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
    have compared : Inside u e f := insideTrans same.symm sf
    have fx := (Key.Index.reads compared ki km x).mp hx
    have fy := (Key.Index.reads compared kj kn y).mp hy
    exact ((membership admitted hx hy).2.mp negative)
      ((membership af fx fy).1.mp positive)
  · exact allNegative smaller family admitted same graph negative

/-- A true universal key forces its body at the current assignment.
The positive origin may live at a different assignment. -/
theorem universalBody
    (smaller : ∀ q, lt q r → Sound h q)
    (family : Key.Family u r (atom 4 i a))
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (graph : Graph u e (atom 4 i a) d) (trueKey : Truth h u E d) :
    ∀ bodyKey, Graph u e a bodyKey → Truth h u E bodyKey := by
  intro bodyKey bodyGraph
  have leaf : Free.Leaf (atom 4 i a) := ⟨i,a,.inr (.inr rfl)⟩
  obtain ⟨b,f,wb,af,sf,other,positive⟩ :=
    (truthLeaf (Key.leaf graph leaf)).mp trueKey
  obtain ⟨v,key,rfl,adds,body⟩ := graph.all
  obtain ⟨b,v',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun j => (adds' j).trans (adds j).symm)
  obtain ⟨wa,rank,measure,rankLow⟩ := family
  obtain ⟨rank',measure'⟩ := Norm.total (num 0) (atom 4 i b) u
  have ranks := Key.measureCoincide wa graph other measure measure'
  rw [← ranks] at measure'
  obtain ⟨x,read⟩ := Diagonal.existsLookup e i
  obtain ⟨f',change⟩ := Assignment.replaceName i x f
  have domain := admitted i x read
  have bodyPositive := SelfInner.instantiate af positive domain change
  obtain ⟨otherKey,otherGraph⟩ := Key.total f' b u
  have selfChange : Assignment.Change e i x e :=
    ⟨read,fun _ _ _ old => old⟩
  have sameKey := Key.release (NormImages.wfAll wa) adds selfChange change
    body moved bodyGraph otherGraph
  have kept : Inside u E f' := insideKept sf
    (fun hidden => (same i hidden x).mpr read) change
  obtain ⟨bodyRank,bodyMeasure⟩ := Norm.total (num 0) b u
  have below : lt bodyRank r :=
    lt_of_lt_of_le (Key.bodySmaller (NormImages.wfAll wb) measure' bodyMeasure) rankLow
  have yes := (smaller bodyRank below u E f' b otherKey (NormImages.wfAll wb)
    bodyMeasure (Assignment.preserves af domain change) kept otherGraph).1 bodyPositive
  rwa [sameKey]

#print axioms negativeLeaf
#print axioms universalBody
end LTF.RULES.KeyTruth
