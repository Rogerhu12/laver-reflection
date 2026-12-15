import LTF.RULES.RankTailRefutationCut
import LTF.RULES.RankTailResponseRules
import LTF.RULES.RankTailAtomicResponses

/-! Fix one query prefix containing every full raw-rule formula
before selecting the actual response and its finite key encoding. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v rows cut k queryCut keyCut t z : M}

private def RulePoint (input output : M) :=
  ∃ head tail env, input = pair head (pair tail env) ∧
    output = pair (atom 3 head tail) env

private theorem rulePointDefined : Definable₂ (RulePoint (M := M)) := by
  unfold Definable₂ RulePoint atom
  repeat' first
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

private theorem rulePointUnique {input output other : M}
    (first : RulePoint input output) (second : RulePoint input other) :
    output = other := by
  obtain ⟨a,b,e,left,value⟩ := first
  obtain ⟨c,d,f,right,another⟩ := second
  have outer := pair_inj (left.symm.trans right)
  have inner := pair_inj outer.2
  have sameHead : a = c := outer.1
  have sameTail : b = d := inner.1
  have sameEnv : e = f := inner.2
  subst c d f
  exact value.trans another.symm

def Queries (rows cut k queryCut : M) :=
  le cut queryCut ∧ le k queryCut ∧
    ∀ head tail env, FiniteCut.At rows head tail env →
      lt (pair (atom 3 head tail) env) queryCut

theorem queries (rows cut k : M) : ∃ queryCut, Queries rows cut k queryCut := by
  obtain ⟨bound,bounded⟩ := CodeMap.partialBounded rulePointDefined
    (fun left right => rulePointUnique left right) rows
  refine ⟨add cut (add k bound),le_add_right cut (add k bound),?_,?_⟩
  · exact le_trans (le_add_right k bound) (le_add_left cut (add k bound))
  · intro head tail env hit
    exact lt_of_lt_of_le
      (bounded (pair head (pair tail env)) (pair (atom 3 head tail) env)
        (Names.bit_lt hit) ⟨head,tail,env,rfl,rfl⟩)
      (le_trans (le_add_left k bound) (le_add_left cut (add k bound)))

theorem Queries.checked
    (box : Queries rows cut k queryCut) (valid : FiniteCut.Valid rows)
    (table : GlobalFiniteTable h u v queryCut t)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) queryCut →
      (Truncate.Read (Coded.Terminal z) c e ↔ mark t c e)) :
    Checked h rows z := by
  intro head tail env hit typed yes
  rcases valid head tail env hit with
    ⟨x,y,a,headEqual,wf,safe,sub⟩ |
    ⟨i,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨i,a,headEqual,tailEqual,wf⟩
  · subst head
    obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 x a)
    have laws := Coded.responseValidAt (q := degree) table matching
      (box.2.2 _ _ _ hit) typed
    exact (Truncate.implication (Coded.terminalDefined z) (atom 4 x a) tail env).mp
      (laws.1 x y a tail rfl wf safe sub rank) yes
  · subst head tail
    obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i (atom 3 a b))
    have laws := Coded.responseValidAt (q := degree) table matching
      (box.2.2 _ _ _ hit) typed
    exact (Truncate.implication (Coded.terminalDefined z)
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mp
      (laws.2.1 i a b rfl wa wb absent rank) yes
  · subst head tail
    obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i a)
    have point := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 (atom 4 i a) a)) (box.2.2 _ _ _ hit)
    have laws := Coded.responseValidAt (q := degree) table matching point typed
    exact laws.2.2 i a rfl wf rank yes

/-- One actual atomic table supplies the encoded assignment,
both source signs and all complete raw clauses. -/
theorem encodeQueries
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (table : GlobalFiniteTable h u v queryCut t)
    (atoms : AtomicResponses.AtomicTable h queryCut t)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c)
    (included : Free.Includes p s u v)
    (box : Queries rows cut k queryCut) (valid : FiniteCut.Valid rows) :
    ∃ z, lt z (pow (num 2) keyCut) ∧
      Signs h p s cut z ∧ Checked h rows z ∧
      ∀ c e, WF c → Assignment.Admissible (names h) e →
        lt (pair c e) queryCut →
        (Truncate.Read (Coded.Terminal z) c e ↔ mark t c e) := by
  obtain ⟨z,small,_,matching⟩ :=
    Coded.encodeAtBound keys table atoms.tableAtoms
  refine ⟨z,small,?_,Queries.checked box valid table matching,matching⟩
  intro c e typed point
  have inside := lt_of_lt_of_le point box.1
  have signs := table.asserts typed inside
  constructor
  · intro marked
    exact (matching c e (formed c e (.inl marked)) typed inside).mpr
      (signs.1 (included.1 c e marked))
  · intro marked read
    exact signs.2 (included.2 c e marked)
      ((matching c e (formed c e (.inr marked)) typed inside).mp read)

#print axioms queries
#print axioms Queries.checked
#print axioms encodeQueries
end LTF.RULES.RankTail.FiniteRefutation
