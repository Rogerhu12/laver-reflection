import LTF.RULES.RankTailRefutationData

/-! A bounded, internally coded refutation of the complete finite
constraint problem. Every assignment receives its actual least
failed constraint. This is Boolean leaf data, not a quantifier
cut-elimination theorem. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Tower (names)
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s rows cut k columns q chosen old z index : M}

theorem visibleDefined (h k : M) : Definable (Visible h k) := by
  unfold Definable Visible
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem failureDefined (h p s rows cut k columns q chosen old : M) :
    Definable₂ (Failure h p s rows cut k columns q chosen old) := by
  unfold Definable₂ Failure FiniteCut.At
  repeat' first
    | apply app₃ Coded.readUniform
    | apply app₂ (ResponsePrefixes.valuedDefined h k)
    | apply app₁ (visibleDefined h k)
    | apply app₂ Coded.universalAtDefined
    | apply SelfInner.admittedDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem Failure.notGood
    (failed : Failure h p s rows cut k columns q chosen old z index) :
    ¬ Good h p s rows cut k columns q chosen old z := by
  intro good
  rcases failed with
    ⟨c,e,_,small,typed,marked,denied⟩ |
    ⟨c,e,_,small,typed,marked,yes⟩ |
    ⟨head,tail,env,_,row,typed,yes,denied⟩ |
    ⟨a,b,_,lower,small,degree,before,denied⟩ |
    ⟨a,b,_,lower,small,degree,visible,denied,yes⟩ |
    ⟨b,_,small,degree,before,denied⟩ |
    ⟨_,denied⟩
  · exact denied ((good.1 c e typed small).1 marked)
  · exact (good.1 c e typed small).2 marked yes
  · exact denied (good.2.1 head tail env row typed yes)
  · exact denied ((good.2.2.1 a b lower small degree).mp before).2
  · exact denied ((good.2.2.1 a b lower small degree).mpr ⟨visible,yes⟩)
  · exact denied (good.2.2.2.1 b small degree before)
  · exact denied good.2.2.2.2

theorem goodOfNoFailure
    (none : ∀ index, ¬ Failure h p s rows cut k columns q chosen old z index) :
    Good h p s rows cut k columns q chosen old z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c e typed small
    constructor
    · intro marked
      apply Classical.byContradiction
      intro denied
      exact none _ (.inl ⟨c,e,rfl,small,typed,marked,denied⟩)
    · intro marked yes
      exact none _ (.inr (.inl ⟨c,e,rfl,small,typed,marked,yes⟩))
  · intro head tail env row typed yes
    apply Classical.byContradiction
    intro denied
    exact none _ (.inr (.inr (.inl ⟨head,tail,env,rfl,row,typed,yes,denied⟩)))
  · intro a b lower small degree
    constructor
    · intro before
      refine ⟨valuedVisible before,?_⟩
      apply Classical.byContradiction
      intro denied
      exact none _ (.inr (.inr (.inr (.inl
        ⟨a,b,rfl,lower,small,degree,before,denied⟩))))
    · rintro ⟨visible,yes⟩
      apply Classical.byContradiction
      intro denied
      exact none _ (.inr (.inr (.inr (.inr (.inl
        ⟨a,b,rfl,lower,small,degree,visible,denied,yes⟩)))))
  · intro b small degree before
    apply Classical.byContradiction
    intro denied
    exact none _ (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨b,rfl,small,degree,before,denied⟩))))))
  · apply Classical.byContradiction
    intro denied
    exact none _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,denied⟩))))))

theorem failed (bad : ¬ Good h p s rows cut k columns q chosen old z) :
    ∃ index, Failure h p s rows cut k columns q chosen old z index := by
  apply Classical.byContradiction
  intro none
  exact bad (goodOfNoFailure (fun index hit => none ⟨index,hit⟩))

theorem goodIff :
    Good h p s rows cut k columns q chosen old z ↔
      ∀ index, ¬ Failure h p s rows cut k columns q chosen old z index :=
  ⟨fun good _ failed => Failure.notGood failed good,goodOfNoFailure⟩

theorem Failure.below
    (failure : Failure h p s rows cut k columns q chosen old z index) :
    lt index (constraintBound cut rows columns q) := by
  let box := add (add cut rows) (pair (S q) (S columns))
  have cutSmall : lt cut (S box) :=
    lt_of_le_of_lt
      (le_trans (le_add_right cut rows)
        (le_add_right (add cut rows) (pair (S q) (S columns))))
      (lt_succ_self box)
  have rowsSmall : lt rows (S box) :=
    lt_of_le_of_lt
      (le_trans (le_add_left cut rows)
        (le_add_right (add cut rows) (pair (S q) (S columns))))
      (lt_succ_self box)
  have observationSmall : lt (pair (S q) (S columns)) (S box) :=
    lt_of_le_of_lt (le_add_left (add cut rows) (pair (S q) (S columns)))
      (lt_succ_self box)
  rcases failure with
    ⟨c,e,rfl,small,_,_,_⟩ |
    ⟨c,e,rfl,small,_,_,_⟩ |
    ⟨head,tail,env,rfl,row,_,_,_⟩ |
    ⟨a,b,rfl,lower,small,_,_,_⟩ |
    ⟨a,b,rfl,lower,small,_,_,_,_⟩ |
    ⟨b,rfl,small,_,_,_⟩ |
    ⟨rfl,_⟩
  · exact pair_lt_pair (num_lt.mpr (by decide)) (lt_trans small cutSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide)) (lt_trans small cutSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide))
      (lt_trans (Names.bit_lt row) rowsSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide))
      (lt_trans (pair_lt_pair
        (lt_trans lower (lt_succ_self q))
        (lt_trans small (lt_succ_self columns))) observationSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide))
      (lt_trans (pair_lt_pair
        (lt_trans lower (lt_succ_self q))
        (lt_trans small (lt_succ_self columns))) observationSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide))
      (lt_trans (lt_trans small
        (lt_trans (lt_succ_self columns) (snd_lt_pair (S q) (S columns))))
        observationSmall)
  · exact pair_lt_pair (num_lt.mpr (by decide)) (zero_lt_succ box)

def First (h p s rows cut k columns q chosen old z index : M) :=
  Failure h p s rows cut k columns q chosen old z index ∧
    ∀ earlier, lt earlier index →
      ¬ Failure h p s rows cut k columns q chosen old z earlier

theorem firstDefined (h p s rows cut k columns q chosen old : M) :
    Definable₂ (First h p s rows cut k columns q chosen old) := by
  unfold Definable₂ First
  apply dp_and
    (app₂ (failureDefined h p s rows cut k columns q chosen old) (dt_var 0) (dt_var 1))
  apply dp_all
  exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
    (dp_not (app₂ (failureDefined h p s rows cut k columns q chosen old)
      (dt_var 1) (dt_var 0)))

theorem firstFailure (bad : ¬ Good h p s rows cut k columns q chosen old z) :
    ∃ index, First h p s rows cut k columns q chosen old z index := by
  obtain ⟨index,hit⟩ := failed bad
  have defined : Definable (Failure h p s rows cut k columns q chosen old z) := by
    unfold Definable
    exact app₂ (failureDefined h p s rows cut k columns q chosen old)
      (dt_const z) (dt_var 0)
  obtain ⟨least,yes,minimal⟩ := Names.least defined index hit
  exact ⟨least,yes,minimal⟩

def graphBound (cut rows columns q keyCut : M) : M :=
  pow (num 2) (pair (pow (num 2) keyCut) (constraintBound cut rows columns q))

/-- The graph has no unclassified or unbounded entries. Its finite
assignment universe and finite constraint universe are both explicit. -/
structure Certificate (h p s rows cut k columns q chosen old keyCut graph : M) : Prop where
  bounded : lt graph (graphBound cut rows columns q keyCut)
  encoded : ∀ entry, bit graph entry ↔
    ∃ z index, entry = pair z index ∧ lt z (pow (num 2) keyCut) ∧
      First h p s rows cut k columns q chosen old z index
  total : ∀ z, lt z (pow (num 2) keyCut) →
    ∃ index, bit graph (pair z index)

variable {keyCut graph other : M}

theorem Certificate.entry
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (hit : bit graph (pair z index)) :
    lt z (pow (num 2) keyCut) ∧
      First h p s rows cut k columns q chosen old z index := by
  obtain ⟨a,b,equal,small,first⟩ := (certificate.encoded (pair z index)).mp hit
  have parts := pair_inj equal
  simpa only [parts.1,parts.2] using (And.intro small first)

theorem Certificate.sound
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (hit : bit graph (pair z index)) :
    lt z (pow (num 2) keyCut) ∧
      lt index (constraintBound cut rows columns q) ∧
      Failure h p s rows cut k columns q chosen old z index := by
  obtain ⟨small,first⟩ := certificate.entry hit
  exact ⟨small,Failure.below first.1,first.1⟩

theorem Certificate.unique
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (left : bit graph (pair z index)) (right : bit graph (pair z other)) :
    index = other := by
  have first := (certificate.entry left).2
  have second := (certificate.entry right).2
  exact le_antisymm
    (le_of_not_lt (fun lower => first.2 other lower second.1))
    (le_of_not_lt (fun lower => second.2 index lower first.1))

theorem Certificate.reject
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (small : lt z (pow (num 2) keyCut)) :
    ¬ Good h p s rows cut k columns q chosen old z := by
  obtain ⟨index,hit⟩ := certificate.total z small
  exact Failure.notGood (certificate.sound hit).2.2

/-- All choices and the complete assignment-to-failure graph are
made by PA leastness and bounded comprehension. No enumeration of
standard naturals or external finite choice is used. -/
theorem build (keyCut : M)
    (bad : ∀ z, lt z (pow (num 2) keyCut) →
      ¬ Good h p s rows cut k columns q chosen old z) :
    ∃ graph, Certificate h p s rows cut k columns q chosen old keyCut graph := by
  let R := fun entry : M => ∃ z index,
    entry = pair z index ∧ lt z (pow (num 2) keyCut) ∧
      First h p s rows cut k columns q chosen old z index
  have defined : Definable R := by
    unfold Definable R
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_and (dp_lt (dt_var 1) (dt_const (pow (num 2) keyCut)))
        (app₂ (firstDefined h p s rows cut k columns q chosen old)
          (dt_var 1) (dt_var 0)))
  have bounded : ∀ entry, R entry →
      lt entry (pair (pow (num 2) keyCut) (constraintBound cut rows columns q)) := by
    rintro entry ⟨z,index,rfl,small,first⟩
    exact pair_lt_pair small (Failure.below first.1)
  obtain ⟨graph,small,reads⟩ := Coded.boundedCode defined
    (pair (pow (num 2) keyCut) (constraintBound cut rows columns q)) bounded
  refine ⟨graph,⟨small,reads,?_⟩⟩
  intro z assigned
  obtain ⟨index,first⟩ := firstFailure (bad z assigned)
  exact ⟨index,(reads (pair z index)).mpr ⟨z,index,rfl,assigned,first⟩⟩

theorem certificateIff (keyCut : M) :
    (∃ graph, Certificate h p s rows cut k columns q chosen old keyCut graph) ↔
      ∀ z, lt z (pow (num 2) keyCut) →
        ¬ Good h p s rows cut k columns q chosen old z :=
  ⟨fun ⟨_,certificate⟩ _ small => certificate.reject small,build keyCut⟩

#print axioms failureDefined
#print axioms goodIff
#print axioms Failure.below
#print axioms Certificate.sound
#print axioms Certificate.unique
#print axioms build
#print axioms certificateIff
end LTF.RULES.RankTail.FiniteRefutation
