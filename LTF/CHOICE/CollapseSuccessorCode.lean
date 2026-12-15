import LTF.CHOICE.CollapseSuccessor
import LTF.CHOICE.CodeJump

/-! Fix a single forcing translation, with the same expression in
every ground model. This is a syntactic choice only. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {b g γ n m p d x z : X} {i j k l u : Nat}

theorem Coded.successor : Coded (fun r a => Collapse.Successor r (a i) (a j)) := by
  refine Coded.congr (P := fun r a =>
    Limit r (a j) ∧ r (a i) (a j) ∧
      (∀ z, r z (a j) → ∃ f, Collapse.Injects r f z (a i)) ∧
      (¬ ∃ f, Collapse.Injects r f (a j) (a i)) ∧
      ∃ K q, Collapse.Product r (a i) (a i) K ∧ Collapse.Injects r q K (a i)) ?_ ?_
  · apply Coded.both Coded.limit
    apply Coded.both Coded.mem
    apply Coded.both
    · apply Coded.all
      apply Coded.imp Coded.mem
      apply Coded.ex
      exact Coded.injects
    apply Coded.both
    · apply Coded.neg
      apply Coded.ex
      exact Coded.injects
    apply Coded.ex
    apply Coded.ex
    exact Coded.both Coded.product Coded.injects
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.limit,h.above,h.lower,h.strict,h.square⟩⟩

def successorCode : Predicate := fun r a => Collapse.Successor r (a 0) (a 1)

theorem translatedSuccessor : ∃ Q, Interprets successorCode Q :=
  Coded.compile (F := successorCode) Coded.successor

noncomputable def successorTest (r : X → X → Prop) (a : Nat → X) : Prop :=
  @Classical.choose Predicate (Interprets successorCode) translatedSuccessor X r a

theorem successorTestSpec : Interprets successorCode successorTest :=
  Classical.choose_spec translatedSuccessor

def five (a b c d e : X) := push (four b c d e) a

theorem Coded.fiveAt {Q : Predicate} (h : Coded Q) :
    Coded (fun r a => Q r (five (a i) (a j) (a k) (a l) (a u))) := by
  apply (h.subst (five i j k l u)).congr
  intro X r a
  apply iff_of_eq
  apply congrArg (Q r)
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def DecidesSuccessor (r : X → X → Prop) (b g γ p d : X) :=
  Ordinal r d ∧ ∃ x y, Check r b γ x ∧ Check r b d y ∧ successorTest r (five p b g x y)

theorem Coded.decidesSuccessor :
    Coded (fun r a => DecidesSuccessor r (a i) (a j) (a k) (a l) (a u)) := by
  unfold DecidesSuccessor
  apply Coded.both Coded.ordinal
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.check (Coded.both Coded.check successorTestSpec.code.fiveAt)

#print axioms Coded.decidesSuccessor
end LTF.CHOICE.Syntax
