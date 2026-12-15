import LTF.B.FromTape.IterateBase
import LTF.B.FromTape.OperationFreshIndex

/-! Compare the hand-written outer Cycle allocator with the scoped
recursion allocator. Only the seed and child formulas are parameters
of the shell lemma; the multiplication and power instances below
close both comparisons without changing either graph's public type. -/
namespace LTF.B.FromTape.Iterate.CycleIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index
open LTF.B.FromTape.OperationFreshIndex (andAt arrowAt negAt allAt exAt)

abbrev sourceFunction := atBinder 2 id
abbrev targetFunction := atBinder 40 id
abbrev sourceSeed := atBinder 21 (atBinder 3 sourceFunction)
abbrev targetSeed := OperationIndex.under 40 id 3
abbrev sourceStep := atBinder 11 (atBinder 10 (atBinder 9 (atBinder 8 sourceFunction)))
abbrev targetStep := OperationIndex.under 40 id 5

private theorem natural31 : OperationSyntax.natural 31 = nat 31 :=
  LTF.UD1.GraphNat.literal (31 : Fin 40) (by decide)

private theorem natural10 : OperationSyntax.natural 10 = nat 10 :=
  LTF.UD1.GraphNat.literal (10 : Fin 11) (by decide)

private theorem natural0 : OperationSyntax.natural 0 = nat 0 := by
  have update : B.Fm.setAt id 0 0 = id := by
    funext i
    by_cases same : i = 0 <;> simp [B.Fm.setAt,same]
  have unchanged : (B.X.natFm 0).subCA 0 0 = B.X.natFm 0 := by
    rw [B.Fm.subCA,update,B.Fm.rename_id]
  exact (congrArg fromB unchanged).trans (by rfl)

private theorem pairSyntax : Assemble.pairs = OperationSyntax.pairs 8 2 0 := by
  change all 8 (imp (mem 8 2) (ex 9 (ex 10
    (conj (leq 9 0) (conj (nat 10) (LTF.UD1.GraphForm.op 11 8 9 10)))))) =
    all 8 (imp (mem 8 2) (ex 9 (ex 10
      (conj (leq 9 0) (conj (OperationSyntax.natural 10)
        (LTF.UD1.GraphForm.op 11 8 9 10))))))
  rw [natural10]

private theorem pairNames :
    Body.Witness.Index.indices sourceFunction Assemble.pairs =
      Body.Witness.Index.indices targetFunction (OperationSyntax.pairs 41 40 0) := by
  rw [pairSyntax]
  exact OperationIndex.pairsForm (2 : Fin 8) 0 (40 : Fin 41) 0
    sourceFunction targetFunction rfl rfl

private theorem totalNames :
    Body.Witness.Index.indices sourceFunction Assemble.total =
      Body.Witness.Index.indices targetFunction (OperationSyntax.totalAt 41 40 0) := by
  change Body.Witness.Index.indices sourceFunction (OperationSyntax.totalAt 9 2 0) =
    Body.Witness.Index.indices targetFunction (OperationSyntax.totalAt 41 40 0)
  exact OperationIndex.totalForm (2 : Fin 9) 0 (40 : Fin 41) 0
    sourceFunction targetFunction rfl rfl

private theorem firstQuery :
    Body.Witness.Index.indices sourceSeed (query 3 21) =
      Body.Witness.Index.indices targetSeed (OperationSyntax.entry 43 40 41 42) := by
  change Body.Witness.Index.indices sourceSeed (LTF.UD1.GraphForm.entry 12 2 3 21) =
    Body.Witness.Index.indices targetSeed (LTF.UD1.GraphForm.entry 43 40 41 42)
  exact OperationFreshIndex.entry 12 43 2 3 21 40 41 42 sourceSeed targetSeed
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.above (by decide))
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide)) rfl rfl rfl

private theorem initialNames {b b' : Formula}
    (seed : Body.Witness.Index.indices sourceSeed b = Body.Witness.Index.indices targetSeed b') :
    Body.Witness.Index.indices sourceFunction (Cycle.startAt b) =
      Body.Witness.Index.indices targetFunction (OperationSyntax.initial 41 40 b') := by
  unfold Cycle.startAt OperationSyntax.initial
  apply exAt sourceFunction targetFunction
  apply exAt (atBinder 3 sourceFunction) (atBinder 41 targetFunction)
  apply andAt sourceSeed targetSeed
  · exact numeralIndices 0 3 41 sourceSeed targetSeed rfl
  · exact andAt sourceSeed targetSeed firstQuery seed

private theorem stepNames {q q' : Formula}
    (step : Body.Witness.Index.indices sourceStep q = Body.Witness.Index.indices targetStep q') :
    Body.Witness.Index.indices sourceFunction (Seed.law q) =
      Body.Witness.Index.indices targetFunction (OperationSyntax.steps 41 40 0 q') := by
  let σ₁ := atBinder 8 sourceFunction
  let τ₁ := atBinder 41 targetFunction
  let σ₂ := atBinder 9 σ₁
  let τ₂ := atBinder 42 τ₁
  let σ₃ := atBinder 10 σ₂
  let τ₃ := atBinder 43 τ₂
  unfold Seed.law OperationSyntax.steps
  apply allAt sourceFunction targetFunction
  apply arrowAt σ₁ τ₁
  · rfl
  · apply allAt σ₁ τ₁
    apply arrowAt σ₂ τ₂
    · exact successorIndices 8 9 41 42 σ₂ τ₂ rfl rfl
    · apply allAt σ₂ τ₂
      apply arrowAt σ₃ τ₃
      · change Body.Witness.Index.indices σ₃ (LTF.UD1.GraphForm.entry 12 2 8 10) =
          Body.Witness.Index.indices τ₃ (LTF.UD1.GraphForm.entry 44 40 41 43)
        exact OperationFreshIndex.entry 12 44 2 8 10 40 41 43 σ₃ τ₃
          (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
          (OperationFreshIndex.below (by decide))
          (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
          (OperationFreshIndex.below (by decide)) rfl rfl rfl
      · apply allAt σ₃ τ₃
        apply arrowAt sourceStep targetStep
        · change Body.Witness.Index.indices sourceStep (LTF.UD1.GraphForm.entry 12 2 9 11) =
            Body.Witness.Index.indices targetStep (LTF.UD1.GraphForm.entry 45 40 42 44)
          exact OperationFreshIndex.entry 12 45 2 9 11 40 42 44 sourceStep targetStep
            (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
            (OperationFreshIndex.below (by decide))
            (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
            (OperationFreshIndex.below (by decide)) rfl rfl rfl
        · exact step

private theorem finalQuery :
    Body.Witness.Index.indices sourceFunction Assemble.finalValue =
      Body.Witness.Index.indices targetFunction (OperationSyntax.entry 41 40 0 32) := by
  change Body.Witness.Index.indices sourceFunction (LTF.UD1.GraphForm.entry 12 2 0 32) =
    Body.Witness.Index.indices targetFunction (LTF.UD1.GraphForm.entry 41 40 0 32)
  exact OperationFreshIndex.entry 12 41 2 0 32 40 0 32 sourceFunction targetFunction
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.above (by decide))
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide)) rfl rfl rfl

/-- The seed is compared under binders 2,3,21 against 40,41,42.
The step is compared under 2,8,9,10,11 against 40,41,42,43,44. -/
theorem implementation {b q b' q' : Formula}
    (seed : Body.Witness.Index.indices sourceSeed b = Body.Witness.Index.indices targetSeed b')
    (step : Body.Witness.Index.indices sourceStep q = Body.Witness.Index.indices targetStep q') :
    Body.Witness.Index.indices id (Cycle.implementation b q) =
      Body.Witness.Index.indices id (OperationSyntax.graph 40 31 0 32 b' q') := by
  unfold Cycle.implementation Cycle.graph OperationSyntax.graph
  apply andAt id id
  · exact congrArg (Body.Witness.Index.indices id) natural31.symm
  · apply andAt id id
    · exact congrArg (Body.Witness.Index.indices id) natural0.symm
    · apply exAt id id
      apply andAt sourceFunction targetFunction
      · exact pairNames
      · apply andAt sourceFunction targetFunction
        · exact totalNames
        · apply andAt sourceFunction targetFunction
          · exact initialNames seed
          · exact andAt sourceFunction targetFunction (stepNames step) finalQuery

private theorem unitNames :
    Body.Witness.Index.indices sourceSeed Base.numeral =
      Body.Witness.Index.indices targetSeed (OperationSyntax.numeral 1 42) := by
  change Body.Witness.Index.indices sourceSeed
      (neg (all 22 (imp (OperationSyntax.numeral 0 22)
        (neg (OperationSyntax.successor 22 21))))) =
    Body.Witness.Index.indices targetSeed
      (neg (all 0 (imp (OperationSyntax.numeral 0 0)
        (neg (OperationSyntax.successor 0 42)))))
  apply negAt sourceSeed targetSeed
  apply allAt sourceSeed targetSeed
  apply arrowAt (atBinder 22 sourceSeed) (atBinder 0 targetSeed)
  · exact numeralIndices 0 22 0 (atBinder 22 sourceSeed) (atBinder 0 targetSeed) rfl
  · exact negAt _ _ (successorIndices 22 21 0 42
      (atBinder 22 sourceSeed) (atBinder 0 targetSeed) rfl rfl)

theorem multiplicationNames :
    Body.Witness.Index.indices id (Cycle.implementation (vacuous 21)
      (fromB (B.ArithGraph.addition (10 : Fin 40) 31 11).body)) =
      Body.Witness.Index.indices id (fromB (B.ArithGraph.multiplication (31 : Fin 40) 0 32).body) := by
  have seed : Body.Witness.Index.indices sourceSeed (vacuous 21) =
      Body.Witness.Index.indices targetSeed (OperationSyntax.numeral 0 42) :=
    numeralIndices 0 21 42 sourceSeed targetSeed rfl
  have child :
      Body.Witness.Index.indices sourceStep (fromB (B.ArithGraph.addition (10 : Fin 40) 31 11).body) =
        Body.Witness.Index.indices targetStep (OperationSyntax.addition 45 43 31 44) :=
    (OperationIndex.addition (10 : Fin 40) 31 11 (43 : Fin 45) 31 44
      sourceStep targetStep rfl rfl rfl).trans
        (congrArg (Body.Witness.Index.indices targetStep) (OperationSyntax.additionEq (43 : Fin 45) 31 44))
  have h := implementation seed child
  exact h.trans (congrArg (Body.Witness.Index.indices id)
    (OperationSyntax.multiplicationEq (31 : Fin 40) 0 32)).symm

theorem exponentiationNames :
    Body.Witness.Index.indices id (Cycle.implementation Base.numeral
      (fromB (B.ArithGraph.multiplication (10 : Fin 40) 31 11).body)) =
      Body.Witness.Index.indices id (fromB (B.ArithGraph.exponentiation (31 : Fin 40) 0 32).body) := by
  have child :
      Body.Witness.Index.indices sourceStep (fromB (B.ArithGraph.multiplication (10 : Fin 40) 31 11).body) =
        Body.Witness.Index.indices targetStep (OperationSyntax.multiplication 45 43 31 44) :=
    (OperationIndex.multiplication (10 : Fin 40) 31 11 (43 : Fin 45) 31 44
      sourceStep targetStep rfl rfl rfl).trans
        (congrArg (Body.Witness.Index.indices targetStep) (OperationSyntax.multiplicationEq (43 : Fin 45) 31 44))
  have h := implementation unitNames child
  exact h.trans (congrArg (Body.Witness.Index.indices id)
    (OperationSyntax.exponentiationEq (31 : Fin 40) 0 32)).symm

#print axioms implementation
#print axioms multiplicationNames
#print axioms exponentiationNames
end LTF.B.FromTape.Iterate.CycleIndex
