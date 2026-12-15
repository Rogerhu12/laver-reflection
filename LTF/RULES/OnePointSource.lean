import LTF.RULES.OnePointBounds
import LTF.RULES.Definable3
import LTF.I.ReadingDef

/-! An ordinary translation below the fixed literal bound cannot contain
an arithmetic value or a leading arithmetic existential. Its remaining
Boolean source is read by the original arithmetic Cell relation. All
four sorts are handled by the actual internal Horn induction. -/
namespace LTF.RULES.OnePoint.Source
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.B.Internal LTF.I.Program
open LTF.I.Translate.Source (Cell)
open Laver.Arith (Term)
variable {M : Type} [Ops M] [IsPA M]

def Value (_t d _j _z p : M) := d = num 0 → le Bounds.limit p

def Matrix (c d p : M) :=
  d = num 0 → lt p Bounds.limit → ∀ a, Cell c a (OnePoint.Holds p)

def Block (k c d p : M) :=
  d = num 0 → lt p Bounds.limit →
    k = num 0 ∧ ∀ a, Cell c a (OnePoint.Holds p)

def Answer (r p : M) :=
  lt p Bounds.limit →
    ∃ c, r = pair (num 0) c ∧ ∀ a, Cell c a (OnePoint.Holds p)

def invariant : PAInd.Inv M := ⟨Value,Matrix,Block,Answer⟩

private theorem defTrue {n : Nat} :
    DP (M := M) (n := n) (fun _ => True) := by
  have d := dp_eq (n := n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private theorem defFalse {n : Nat} :
    DP (M := M) (n := n) (fun _ => False) := by
  simpa using dp_not (defTrue (M := M) (n := n))

private theorem defNode {n : Nat} {f g : (Fin n → M) → M}
    (tag : Nat) (left : DT f) (right : DT g) :
    DT (fun e => node tag (f e) (g e)) :=
  dt_pair (dt_const _) (dt_pair left right)

private theorem accurateDefined : Definable₄ (Accurate (M := M)) := by
  unfold Definable₄ Accurate Entry Ready S id
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply defNode
    | apply dt_add
    | apply dt_pow
    | apply defTrue
    | apply defFalse
    | apply dp_tb
    | apply dp_mark
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

private theorem cellDefined :
    Definable₃ (fun c a p : M => Cell c a (OnePoint.Holds p)) := by
  unfold Definable₃ Cell Large Force LTF.A.Model.Value
  repeat' first
    | apply app₁ OnePoint.holdsDefined
    | apply dp_closed
    | apply app₄ accurateDefined
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem defined : PAInd.Defined (invariant (M := M)) := by
  constructor
  all_goals
    dsimp only [invariant,Value,Matrix,Block,Answer,le]
    repeat' first
      | apply app₃ cellDefined
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex

theorem variableRule (i l j z : M) :
    Value (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro zero
  rw [add_succ] at zero
  exact (succ_ne_zero _ zero).elim

theorem zero (d j z : M) :
    Value (node 1 (num 0) (num 0)) d j z (LTF.I.Translate.Internal.emptyAt z) :=
  fun _ => Bounds.zeroLarge z

theorem successor {a d j p : M}
    (old : Value a d (S j) (high j) p) (z : M) :
    Value (node 2 a (num 0)) d j z (LTF.I.Translate.Internal.succAt j z p) :=
  fun same => le_trans (old same) (le_of_lt (Bounds.succChild j z p))

theorem binaryValue (tag : Nat) (g : B.ArithGraph.Ternary) {a b d j p q : M}
    (left : Value a d (S (S j)) (high j) p)
    (_right : Value b d (S (S j)) (high (S j)) q) (z : M) :
    Value (node tag a b) d j z (opAt g j z p q) :=
  fun same => le_trans (left same) (le_of_lt (Bounds.twoLeft j p q _))

theorem relationValue (tag : Nat) {a b d p q : M}
    (left : Value a d (S (S d)) (high d) p)
    (_right : Value b d (S (S d)) (high (S d)) q) :
    Matrix (node (tag + 6) a b) d (relationAt tag d p q) := by
  intro same small a
  exact (not_lt_of_le
    (le_trans (left same) (le_of_lt (Bounds.twoLeft d p q _))) small).elim

theorem implication {a b d p q : M} (left : Matrix a d p) (right : Matrix b d q) :
    Matrix (node 8 a b) d (bin 3 p q) := by
  intro same small env
  have lp := left same (lt_trans (Bounds.leftChild 3 p q) small) env
  have rp := right same (lt_trans (Bounds.rightChild 3 p q) small) env
  exact (I.Translate.Source.impCell lp rp).changeTruth
    (OnePoint.implication p q).symm

private theorem conjunctionTruth (p q : M) :
    OnePoint.Holds (conj p q) ↔ (OnePoint.Holds p ∧ OnePoint.Holds q) := by
  change OnePoint.Holds (H6.Choice.negCode
    (H6.Diagonal.atom 3 p (H6.Choice.negCode q))) ↔ _
  rw [OnePoint.negative,OnePoint.implication,OnePoint.negative]
  constructor
  · intro no
    have hp : OnePoint.Holds p := Classical.byContradiction (fun np =>
      no (fun yes => (np yes).elim))
    have hq : OnePoint.Holds q := Classical.byContradiction (fun nq =>
      no (fun _ => nq))
    exact ⟨hp,hq⟩
  · exact fun both alleged => alleged both.1 both.2

theorem conjunction {a b d p q : M} (left : Matrix a d p) (right : Matrix b d q) :
    Matrix (node 9 a b) d (conj p q) := by
  intro same small env
  have lp := left same (lt_trans (Bounds.conjLeft p q) small) env
  have rp := right same (lt_trans (Bounds.conjRight p q) small) env
  exact (I.Translate.Source.conjCell lp rp).changeTruth (conjunctionTruth p q).symm

theorem bottom (d : M) :
    Matrix (node 10 (num 0) (num 0)) d (botCode M) := by
  intro _ _ env
  apply (I.Translate.Source.bot env).changeTruth
  constructor
  · exact False.elim
  · intro bad
    exact (OnePoint.negative _).mp bad
      ((OnePoint.universal (num 0) (H6.Diagonal.atom 0 (num 0) (num 0))).mpr
        (OnePoint.equality _ _))

theorem boundedAll {a b d p q : M}
    (left : Value a d (S (S d)) (high (S d)) p)
    (_right : Matrix b (S d) q) : Matrix (node 11 a b) d (allAt d p q) := by
  intro same small env
  exact (not_lt_of_le
    (le_trans (left same) (le_of_lt (Bounds.allLeft d p q))) small).elim

theorem boundedExists {a b d p q : M}
    (left : Value a d (S (S d)) (high (S d)) p)
    (_right : Matrix b (S d) q) : Matrix (node 12 a b) d (exAt d p q) := by
  intro same small env
  exact (not_lt_of_le
    (le_trans (left same) (le_of_lt (Bounds.exLeft d p q))) small).elim

theorem blockZero {a d p : M} (source : Matrix a d p) : Block (num 0) a d p :=
  fun same small => ⟨rfl,source same small⟩

theorem blockSucc {k a d p : M} (_source : Block k a (S d) p) :
    Block (S k) a d (wrap d p) := by
  intro _ small
  exact (not_lt_of_le (Bounds.wrapLarge d p) small).elim

theorem result {k a p : M} (source : Block k a (num 0) p) : Answer (pair k a) p := by
  intro small
  obtain ⟨same,cells⟩ := source rfl small
  exact ⟨a,congrArg (fun k => pair k a) same,cells⟩

private theorem termAt (e : Fin 10 → M) (t d j z p : T) :
    Good (invariant (M := M)) (val e (value t d j z p)) ↔
      Value (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff invariant (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem matrixAt (e : Fin 10 → M) (t d p : T) :
    Good (invariant (M := M)) (val e (matrix t d p)) ↔
      Matrix (val e t) (val e d) (val e p) :=
  matrix_iff invariant (val e t) (val e d) (val e p)

private theorem blockAt (e : Fin 10 → M) (k t d p : T) :
    Good (invariant (M := M)) (val e (block k t d p)) ↔
      Block (val e k) (val e t) (val e d) (val e p) :=
  block_iff invariant (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (e : Fin 10 → M) (t p : T) :
    Good (invariant (M := M)) (val e (nodeT 6 [t,p])) ↔ Answer (val e t) (val e p) :=
  answer_iff invariant (val e t) (val e p)

private theorem evalEx (e : Fin 10 → M) (i p : T) :
    val e (exF i p) = someAt (val e i) (val e p) := rfl

private theorem evalAnd (e : Fin 10 → M) (p q : T) :
    val e (andF p q) = conj (val e p) (val e q) := rfl

private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (localize i x p) = loc i (val e x) (val e p) := rfl

private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private theorem stableBinary (tag : Nat) (g : B.ArithGraph.Ternary) :
    Stable (Good (invariant (M := M))) (LTF.I.Translate.binary tag g) := by
  unfold LTF.I.Translate.binary
  simp only [Stable,two,termAt,evalEx,evalAnd,evalLoc,evalNum]
  exact fun e left right => binaryValue tag g (j := e 3) left right (e 4)

private theorem stableTerms (c : Clause) (member : c ∈ terms) :
    Stable (Good (invariant (M := M))) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => variableRule (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zero (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e left _ => successor (j := e 2) left (e 3)
  · exact stableBinary 3 B.ArithGraph.addition
  · exact stableBinary 4 B.ArithGraph.multiplication
  · exact stableBinary 5 B.ArithGraph.exponentiation

private theorem stableFormulas (c : Clause) (member : c ∈ formulas) :
    Stable (Good (invariant (M := M))) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Stable,fact,one,relation,bounded,two,termAt,matrixAt,blockAt,answerAt,
      Bool.false_eq_true,ite_true,ite_false]
  · exact fun e left right => relationValue 0 (d := e 2) left right
  · exact fun e left right => relationValue 1 (d := e 2) left right
  · exact fun _ left right => implication left right
  · exact fun _ left right => conjunction left right
  · exact fun e _ _ => bottom (e 2)
  · exact fun e left right => boundedAll (d := e 2) left right
  · exact fun e left right => boundedExists (d := e 2) left right
  · exact fun _ left _ => blockZero left
  · exact fun e left _ => blockSucc (d := e 2) left
  · exact fun _ left _ => result left

/-- The source and translated output are arbitrary internal codes. -/
theorem ordinarySmall {r p : M}
    (translated : sat (ext r (ext p Fin.elim0)) I.Translate.ordinary)
    (small : lt p Bounds.limit) :
    ∃ c, r = pair (num 0) c ∧ ∀ a, Cell c a (OnePoint.Holds p) := by
  have out : Answer r p := by
    refine parallel defined ?_ translated
    intro c member
    rcases List.mem_append.mp member with term | formula
    · exact stableTerms c term
    · exact stableFormulas c formula
  exact out small

theorem ordinaryTruth {r p : M}
    (translated : sat (ext r (ext p Fin.elim0)) I.Translate.ordinary)
    (small : lt p Bounds.limit) :
    OnePoint.Holds p ↔ LTF.I.Translate.Internal.TrueBlock r := by
  obtain ⟨c,rfl,cells⟩ := ordinarySmall translated small
  constructor
  · intro yes
    exact ⟨num 0,c,rfl,(PrefixPA.zero c (num 0)).mpr ((cells (num 0)).truth.mpr yes)⟩
  · rintro ⟨k,b,same,accepted⟩
    have fields := pair_inj same
    rw [← fields.1,← fields.2,PrefixPA.zero] at accepted
    exact (cells (num 0)).truth.mp accepted

#print axioms defined
#print axioms ordinarySmall
#print axioms ordinaryTruth
end LTF.RULES.OnePoint.Source
