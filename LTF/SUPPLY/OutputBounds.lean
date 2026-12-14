import LTF.SUPPLY.OutputSyntax
import LTF.H6.Free

/-! Strict bounds for the actual output subcodes. Every index and
child code is an arbitrary element of the supplied PA model. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate.Internal

variable {M : Type} [Ops M] [IsPA M]

theorem conjLeft_lt (p q : M) : lt p (conj p q) :=
  lt_trans (H6.Choice.leftSmall 3 p (unary 2 q))
    (H6.Choice.negSmall (bin 3 p (unary 2 q)))

theorem conjRight_lt (p q : M) : lt q (conj p q) :=
  lt_trans (H6.Choice.negSmall q)
    (lt_trans (H6.Choice.rightSmall 3 p (unary 2 q))
      (H6.Choice.negSmall (bin 3 p (unary 2 q))))

theorem someBody_lt (i p : M) : lt p (someAt i p) :=
  lt_trans (H6.Choice.negSmall p)
    (lt_trans (H6.Choice.rightSmall 4 i (unary 2 p))
      (H6.Choice.negSmall (bin 4 i (unary 2 p))))

theorem twoBody_lt (j p q r : M) :
    lt (conj p (conj q r)) (twoAt j p q r) :=
  lt_trans (someBody_lt (high (S j)) (conj p (conj q r)))
    (someBody_lt (high j) (someAt (high (S j)) (conj p (conj q r))))

theorem twoBounds (j p q r : M) :
    lt p (twoAt j p q r) ∧ lt q (twoAt j p q r) ∧ lt r (twoAt j p q r) := by
  have body := twoBody_lt j p q r
  have tail := lt_trans (conjRight_lt p (conj q r)) body
  exact ⟨lt_trans (conjLeft_lt p (conj q r)) body,
    lt_trans (conjLeft_lt q r) tail,lt_trans (conjRight_lt q r) tail⟩

theorem successorChild_lt (j z p : M) : lt p (succAt j z p) := by
  change lt p (someAt (high j) (conj p _))
  exact lt_trans (conjLeft_lt _ _) (someBody_lt _ _)

theorem operationBounds (o : Op) (j z p q : M) :
    lt p (operation o j z p q) ∧ lt q (operation o j z p q) := by
  have bounds := twoBounds j p q
    (loc 0 (high j) (loc 1 (high (S j)) (loc 2 z (num o.template.code))))
  exact ⟨bounds.1,bounds.2.1⟩

theorem relationBounds (k : Nat) (d p q : M) :
    lt p (relationAt k d p q) ∧ lt q (relationAt k d p q) := by
  have bounds := twoBounds d p q (bin k (high d) (high (S d)))
  exact ⟨bounds.1,bounds.2.1⟩

theorem allBounds (d p q : M) :
    lt p (allAt d p q) ∧ lt q (allAt d p q) := by
  have body := someBody_lt (high (S d))
    (conj p (bin 4 (high d) (bin 3 (guardAt d) q)))
  have tail := lt_trans (conjRight_lt p (bin 4 (high d) (bin 3 (guardAt d) q))) body
  have implication := lt_trans (H6.Choice.rightSmall 4 (high d) (bin 3 (guardAt d) q)) tail
  exact ⟨lt_trans (conjLeft_lt p _) body,
    lt_trans (H6.Choice.rightSmall 3 (guardAt d) q) implication⟩

theorem exBounds (d p q : M) :
    lt p (exAt d p q) ∧ lt q (exAt d p q) := by
  have body := someBody_lt (high (S d))
    (conj p (someAt (high d) (conj (guardAt d) q)))
  have tail := lt_trans (conjRight_lt p (someAt (high d) (conj (guardAt d) q))) body
  have conjunction := lt_trans (someBody_lt (high d) (conj (guardAt d) q)) tail
  exact ⟨lt_trans (conjLeft_lt p _) body,
    lt_trans (conjRight_lt (guardAt d) q) conjunction⟩

#print axioms operationBounds
#print axioms relationBounds
#print axioms allBounds
#print axioms exBounds
end LTF.SUPPLY.Output
