import LTF.RULES.RankTailRefutationGraph
import LTF.RULES.RankTailPersistent

/-! The signed source assumptions actually used by a finite failure
graph. They are literal bounded source pairs, not merely value keys. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s rows cut k columns q chosen old keyCut graph a d c e z : M}

def Used (tag : Nat) (graph c e : M) :=
  ∃ z, bit graph (pair z (pair (num tag) (pair c e)))

def Sources (graph a d : M) :=
  (∀ c e, mark a c e ↔ Used 0 graph c e) ∧
  (∀ c e, mark d c e ↔ Used 1 graph c e)

theorem usedDefined (tag : Nat) (graph : M) :
    Definable₂ (Used tag graph) := by
  unfold Definable₂ Used
  apply dp_ex
  exact dp_bit (dt_const graph)
    (dt_pair (dt_var 0)
      (dt_pair (dt_const (num tag)) (dt_pair (dt_var 1) (dt_var 2))))

private theorem Failure.positive
    (failed : Failure h p s rows cut k columns q chosen old z
      (pair (num 0) (pair c e))) :
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧ mark p c e := by
  rcases failed with
    ⟨f,g,equal,small,typed,marked,_⟩ |
    ⟨f,g,equal,_,_,_,_⟩ |
    ⟨head,tail,env,equal,_,_,_,_⟩ |
    ⟨degree,key,equal,_,_,_,_,_⟩ |
    ⟨degree,key,equal,_,_,_,_,_,_⟩ |
    ⟨key,equal,_,_,_,_⟩ |
    ⟨equal,_⟩
  · have parts := pair_inj (pair_inj equal).2
    simpa only [parts.1,parts.2] using (And.intro small ⟨typed,marked⟩)
  · have clash : (0 : Nat) = 1 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (0 : Nat) = 2 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (0 : Nat) = 3 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (0 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (0 : Nat) = 5 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (0 : Nat) = 6 := num_inj.mp (pair_inj equal).1
    cases clash

private theorem Failure.negative
    (failed : Failure h p s rows cut k columns q chosen old z
      (pair (num 1) (pair c e))) :
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧ mark s c e := by
  rcases failed with
    ⟨f,g,equal,_,_,_,_⟩ |
    ⟨f,g,equal,small,typed,marked,_⟩ |
    ⟨head,tail,env,equal,_,_,_,_⟩ |
    ⟨degree,key,equal,_,_,_,_,_⟩ |
    ⟨degree,key,equal,_,_,_,_,_,_⟩ |
    ⟨key,equal,_,_,_,_⟩ |
    ⟨equal,_⟩
  · have clash : (1 : Nat) = 0 := num_inj.mp (pair_inj equal).1
    cases clash
  · have parts := pair_inj (pair_inj equal).2
    simpa only [parts.1,parts.2] using (And.intro small ⟨typed,marked⟩)
  · have clash : (1 : Nat) = 2 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (1 : Nat) = 3 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (1 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (1 : Nat) = 5 := num_inj.mp (pair_inj equal).1
    cases clash
  · have clash : (1 : Nat) = 6 := num_inj.mp (pair_inj equal).1
    cases clash

theorem Certificate.usedPositive
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (used : Used 0 graph c e) :
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧ mark p c e := by
  obtain ⟨z,hit⟩ := used
  exact Failure.positive (certificate.sound hit).2.2

theorem Certificate.usedNegative
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (used : Used 1 graph c e) :
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧ mark s c e := by
  obtain ⟨z,hit⟩ := used
  exact Failure.negative (certificate.sound hit).2.2

theorem Certificate.usedIncludes
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (sources : Sources graph a d) : Free.Includes a d p s :=
  ⟨fun c e hit => (certificate.usedPositive ((sources.1 c e).mp hit)).2.2,
    fun c e hit => (certificate.usedNegative ((sources.2 c e).mp hit)).2.2⟩

private theorem encodeUsed (tag : Nat) (graph cut : M)
    (bounded : ∀ c e, Used tag graph c e → lt (pair c e) cut) :
    ∃ code, lt code (pow (num 2) cut) ∧
      ∀ c e, mark code c e ↔ Used tag graph c e := by
  let P := fun index : M => ∃ c e, index = pair c e ∧ Used tag graph c e
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (usedDefined tag graph) (dt_var 1) (dt_var 0))
  obtain ⟨code,small,reads⟩ := Coded.boundedCode defined cut (by
    rintro index ⟨c,e,rfl,used⟩
    exact bounded c e used)
  refine ⟨code,small,?_⟩
  intro c e
  constructor
  · intro hit
    obtain ⟨f,g,equal,used⟩ := (reads (pair c e)).mp hit
    have parts := pair_inj equal
    simpa only [parts.1,parts.2] using used
  · exact fun used => (reads (pair c e)).mpr ⟨c,e,rfl,used⟩

theorem collectSources
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph) :
    ∃ a d, lt a (pow (num 2) cut) ∧ lt d (pow (num 2) cut) ∧ Sources graph a d := by
  obtain ⟨a,smallA,positive⟩ := encodeUsed 0 graph cut
    (fun _ _ used => (certificate.usedPositive used).1)
  obtain ⟨d,smallD,negative⟩ := encodeUsed 1 graph cut
    (fun _ _ used => (certificate.usedNegative used).1)
  exact ⟨a,d,smallA,smallD,positive,negative⟩

theorem Failure.mono {index : M}
    (keep : Free.Includes a d p s)
    (failed : Failure h a d rows cut k columns q chosen old z index) :
    Failure h p s rows cut k columns q chosen old z index := by
  rcases failed with positive | negative | other
  · obtain ⟨c,e,equal,small,typed,marked,denied⟩ := positive
    exact .inl ⟨c,e,equal,small,typed,keep.1 c e marked,denied⟩
  · obtain ⟨c,e,equal,small,typed,marked,yes⟩ := negative
    exact .inr (.inl ⟨c,e,equal,small,typed,keep.2 c e marked,yes⟩)
  · exact .inr (.inr other)

/-- The chosen failure at every graph entry is still a failure after
discarding all source assumptions not used anywhere in this graph. -/
theorem Certificate.usedFailure {index : M}
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (sources : Sources graph a d) (hit : bit graph (pair z index)) :
    Failure h a d rows cut k columns q chosen old z index := by
  rcases (certificate.sound hit).2.2 with positive | negative | other
  · obtain ⟨c,e,equal,small,typed,_,denied⟩ := positive
    have used : Used 0 graph c e := ⟨z,by simpa only [equal] using hit⟩
    exact .inl ⟨c,e,equal,small,typed,(sources.1 c e).mpr used,denied⟩
  · obtain ⟨c,e,equal,small,typed,_,yes⟩ := negative
    have used : Used 1 graph c e := ⟨z,by simpa only [equal] using hit⟩
    exact .inr (.inl ⟨c,e,equal,small,typed,(sources.2 c e).mpr used,yes⟩)
  · exact .inr (.inr other)

/-- The entire refutation, including leastness of every chosen
failure, now has exactly the finite extracted source assumptions. -/
theorem Certificate.retarget
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (sources : Sources graph a d) :
    Certificate h a d rows cut k columns q chosen old keyCut graph := by
  have keep := certificate.usedIncludes sources
  have first {z index : M} (hit : bit graph (pair z index)) :
      First h a d rows cut k columns q chosen old z index := by
    refine ⟨certificate.usedFailure sources hit,?_⟩
    intro earlier smaller failed
    exact (certificate.entry hit).2.2 earlier smaller (Failure.mono keep failed)
  refine ⟨certificate.bounded,?_,certificate.total⟩
  intro entry
  constructor
  · intro hit
    obtain ⟨z,index,equal,small,_⟩ := (certificate.encoded entry).mp hit
    have row : bit graph (pair z index) := by simpa only [equal] using hit
    exact ⟨z,index,equal,small,first row⟩
  · rintro ⟨z,index,equal,small,selected⟩
    obtain ⟨other,hit⟩ := certificate.total z small
    have otherFirst := first hit
    have same : index = other :=
      le_antisymm
        (le_of_not_lt (fun smaller => selected.2 other smaller otherFirst.1))
        (le_of_not_lt (fun smaller => otherFirst.2 index smaller selected.1))
    simpa only [equal,same] using hit

#print axioms Certificate.usedPositive
#print axioms Certificate.usedNegative
#print axioms collectSources
#print axioms Certificate.retarget
end LTF.RULES.RankTail.FiniteRefutation
