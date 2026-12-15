import LTF.RULES.Undecided
import LTF.H6.SubstLogic
import LTF.B.Equations

/-! Literal equality of normalized codes is not a cross-environment
substitution theorem. Both assignments here are admitted at height zero;
the source formula does not even contain the updated variable. -/
namespace LTF.RULES.MixedNames
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
variable {M : Type} [Ops M] [IsPA M]

def value : M := Names.ord (num 0) (num 1)
def environment : M := pair value (num 0)
def body : M := atom 0 (num 1) (num 1)
def changedBody : M := atom 0 (num 0) (num 0)

private theorem zeroCode : Names.ord (num 0 : M) (num 0) = num 1 := by
  rw [Names.ord,mul_zero,pair,pow_zero,one_mul,S,mul_zero,zero_add]

theorem different : (value : M) ≠ num 1 :=
  fun h => B.HeadCheck.oneNe (Names.ord_inj (h.trans zeroCode.symm)).2

private theorem other {i : M} (ne : i ≠ num 0) :
    Lookup environment i (num 1) := by
  obtain ⟨j,rfl⟩ := (zero_or_succ i).resolve_left ne
  exact (Assignment.tail _ _ _ _).mpr (Assignment.nilValue _)

theorem atOne : Lookup (environment : M) (num 1) (num 1) :=
  other B.HeadCheck.oneNe

theorem update : Choice.Next (environment : M) (num 0) (num 1) (num 0) := by
  refine ⟨⟨Assignment.nilValue _,?_⟩,fun u low _ => not_lt_zero u low⟩
  intro j ne z hz
  rw [Diagonal.unique hz (other ne)]
  exact Assignment.nilValue _

theorem admitted :
    Assignment.Admissible (Tower.names (num 0)) (environment : M) ∧
    Assignment.Admissible (Tower.names (num 0)) (num 0 : M) :=
  ⟨Paths.base (Names.finite_dom (num 1) (num 0)),
    Assignment.admissibleNil (Assignment.defaultDomain _)⟩

private theorem sourceFirst :
    Aliases.First (num 0 : M) environment (num 1) (num 1) := by
  refine ⟨.inl rfl,?_⟩
  intro k small allowed
  rw [numeral 0] at small
  obtain rfl := (lt_succ.mp small).resolve_left (not_lt_zero k)
  rcases allowed with bad | ⟨_,_,z,hz,zero⟩
  · exact B.HeadCheck.oneNe bad
  · have left : value = z := Diagonal.unique (Assignment.first _ _) zero
    have right : z = num 1 := Diagonal.unique hz atOne
    exact different (left.trans right)

private theorem changedFirst :
    Aliases.First (num 0 : M) (num 0) (num 1) (num 0) := by
  refine ⟨.inr ⟨?_,?_,num 1,Assignment.nilValue _,Assignment.nilValue _⟩,
    fun k small _ => not_lt_zero k small⟩
  · exact fun hit => not_lt_zero _ (Names.bit_lt hit)
  · exact fun hit => not_lt_zero _ (Names.bit_lt hit)

theorem sourceGraph :
    Norm.Graph (num 0 : M) environment body body :=
  Norm.record (Norm.empty (environment : M))
    (.inr ⟨num 1,num 1,num 1,num 1,
      .inl ⟨sourceFirst,sourceFirst,.inl ⟨rfl,rfl⟩⟩⟩)

theorem changedGraph :
    Norm.Graph (num 0 : M) (num 0) body changedBody :=
  Norm.record (Norm.empty (num 0 : M))
    (.inr ⟨num 1,num 1,num 0,num 0,
      .inl ⟨changedFirst,changedFirst,.inl ⟨rfl,rfl⟩⟩⟩)

theorem codesDiffer : (body : M) ≠ changedBody :=
  fun h => B.HeadCheck.oneNe (pair_inj (pair_inj h).2).1

theorem outputsDiffer {a d : M}
    (left : Norm.Graph (num 0) environment body a)
    (right : Norm.Graph (num 0) (num 0) body d) : a ≠ d := by
  rw [Norm.unique left sourceGraph,Norm.unique right changedGraph]
  exact codesDiffer

def formula : B.Fm := .imp (.all 0 (.eq 1 1)) (.eq 1 1)
def tape : B.Tape := B.single (.inst 0 1 (.eq 1 1)) formula

theorem free : (B.Fm.eq 1 1).free 0 = false := rfl
theorem safe : (B.Fm.eq 1 1).safe 0 1 = true := rfl
theorem substitution : (B.Fm.eq 1 1).sub 0 1 = .eq 1 1 := rfl
theorem checked (t : B.Theory) : B.check t tape formula = true :=
  B.single_correct rfl

#print axioms outputsDiffer
#print axioms update
#print axioms admitted
#print axioms checked
end LTF.RULES.MixedNames
