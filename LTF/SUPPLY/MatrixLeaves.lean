import LTF.SUPPLY.OutputLeaf
import LTF.SUPPLY.BooleanValues
import LTF.H6.FreeIntro
import LTF.H6.Binding

/-! A common value for each primitive leaf of an internal matrix.
Unrelated leaves retain their positive reading. The construction
uses PA bounded comprehension and makes no enumeration of syntax. -/
namespace LTF.SUPPLY.MatrixLeaves
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.H6
open LTF.H6.Free
open LTF.H6.Binders (Pos)
open LTF.I.Translate
open LTF.I.Translate.PAInd
open LTF.I.Translate.Internal
open LTF.SUPPLY.Output

variable {M : Type} [Ops M] [IsPA M]

def Neg (c e : M) :=
  Negative (Tower.names (num 0)) (Choice.chart Tower.selector) c e

def HasSource (d leaf : M) :=
  ∃ c, Derived program (matrixRow c d (unary 2 leaf))

def Active (n d leaf : M) :=
  lt (unary 2 leaf) n ∧ HasSource d leaf

def Meaning (n d a e leaf : M) :=
  (Active n d leaf ∧ LeafValue d a leaf) ∨
    (¬ Active n d leaf ∧ Pos leaf e)

/-- The precise primitive input for a primitive leaf. -/
def PrimitiveAt (d a e leaf : M) :=
  ∀ c, Derived program (matrixRow c d (unary 2 leaf)) →
    (Pos (unary 2 leaf) e → Holds c a) ∧
    (Neg (unary 2 leaf) e → ¬ Holds c a)

theorem meaningAt {n d a e leaf : M} (present : Active n d leaf) :
    Meaning n d a e leaf ↔ LeafValue d a leaf := by
  constructor
  · rintro (⟨_,value⟩ | ⟨absent,_⟩)
    · exact value
    · exact (absent present).elim
  · exact fun value => .inl ⟨present,value⟩

theorem positiveMeaning {n d a e leaf : M}
    (primitive : lt (unary 2 leaf) n → PrimitiveAt d a e leaf) (yes : Pos leaf e) :
    Meaning n d a e leaf := by
  by_cases present : Active n d leaf
  · obtain ⟨c,derived⟩ := present.2
    exact .inl ⟨present,⟨c,derived,(primitive present.1 c derived).2 (Intro.deny yes)⟩⟩
  · exact .inr ⟨present,yes⟩

theorem negativeMeaning {n d a e leaf : M}
    (primitive : lt (unary 2 leaf) n → PrimitiveAt d a e leaf) (no : Neg leaf e) :
    ¬ Meaning n d a e leaf := by
  intro value
  rcases value with ⟨⟨small,c,derived⟩,falseSource⟩ | ⟨_,yes⟩
  · exact ((leafValue_iff derived).mp falseSource)
      ((primitive small c derived).1 (Intro.negate no))
  · exact Free.exclude yes no

theorem sourceDef : Definable₂ (HasSource (M := M)) := by
  have der := derivedDef (M := M) program
  unfold Definable₂ HasSource matrixRow unary
  repeat' first
    | apply app₁ der
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem positiveDef : Definable₂ (Pos (M := M)) := by
  let p : Laver.Arith.Form 2 :=
    positiveF Tower.selector (.num 0) (.var 0) (.var 1)
  have spec (e : Fin 2 → M) : sat e p ↔ Pos (e 0) (e 1) :=
    sat_positive e Tower.selector (.num 0) (.var 0) (.var 1)
  have eq : (fun e : Fin 2 → M => Pos (e 0) (e 1)) =
      (fun e => sat e p) := funext fun e => propext (spec e).symm
  unfold Definable₂
  rw [eq]
  exact dp_sat p (fun e => e) dt_var

theorem meaningDef (n : M) : Definable₄ (Meaning n) := by
  unfold Definable₄ Meaning Active unary
  repeat' first
    | apply app₂ sourceDef
    | apply dpLeafValue
    | apply app₂ positiveDef
    | apply dp_and
    | apply dp_lt
    | apply dt_pair
    | apply dp_or
    | apply dp_not
    | apply dt_var
    | apply dt_const

theorem meaningTable (d a e n : M) :
    ∃ q, ∀ c, lt c n → (bit q c ↔ Meaning n d a e c) := by
  have defined : Definable (fun c => lt c n ∧ Meaning n d a e c) :=
    dp_and (dp_lt (dt_var 0) (dt_const n))
      (app₄ (meaningDef n) (dt_const d) (dt_const a) (dt_const e) (dt_var 0))
  obtain ⟨q,read,_⟩ := Names.code_of
    (P := fun c => lt c n ∧ Meaning n d a e c) defined n (fun _ h => h.1)
  exact ⟨q,fun c low => (read c).trans ⟨And.right,fun value => ⟨low,value⟩⟩⟩

/-- One table respects every occurrence of a translated primitive leaf
and both forced signs of every Boolean expression below the cutoff. -/
theorem common (d a e n : M)
    (primitive : ∀ leaf, lt leaf n → Leaf leaf →
      lt (unary 2 leaf) n → PrimitiveAt d a e leaf) :
    ∃ t, Laws n t ∧
      (∀ leaf, lt leaf n → Leaf leaf → lt (unary 2 leaf) n → HasSource d leaf →
        (bit t leaf ↔ LeafValue d a leaf)) ∧
      (∀ c, lt c n →
        (Pos c e → bit t c) ∧ (Neg c e → ¬ bit t c)) := by
  obtain ⟨q,read⟩ := meaningTable d a e n
  obtain ⟨t,values⟩ := Boolean.valuation q n
  refine ⟨t,values.1,?_,?_⟩
  · intro leaf low isLeaf small present
    exact (values.2 leaf low isLeaf).trans
      ((read leaf low).trans (meaningAt ⟨small,present⟩))
  · intro c low
    apply Boolean.reflectValuation Tower.selector (num 0) q n t c e values low
    · intro leaf bound isLeaf yes
      exact (read leaf bound).mpr
        (positiveMeaning (primitive leaf bound isLeaf) yes)
    · intro leaf bound isLeaf no truth
      exact negativeMeaning (primitive leaf bound isLeaf) no
        ((read leaf bound).mp truth)

#print axioms meaningTable
#print axioms common
end LTF.SUPPLY.MatrixLeaves
