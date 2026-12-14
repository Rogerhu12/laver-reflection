import LTF.EXPORT.TranslationContext
import LTF.EXPORT.TranslationScope
import LTF.EXPORT.TranslationNames

/-! A comparison retains the self-replacement certificates for both
sides and the absence of the shared parameter from the written side. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.B.FromTape
open LTF.B.FromTape.Translate
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

structure Related (C : M) (r : Nat) (a b : M) : Prop where
  both : Both C a b
  sourceSelf : Self a
  targetSelf : Self b
  targetAbsent : Absent b (num r)

namespace Related
variable {C a b c d : M} {r : Nat}

theorem refl (wC : Formed C) (wa : Formed a) (self : Self a)
    (away : Absent a (num r)) : Related C r a a :=
  ⟨Both.refl wC wa,self,self,away⟩

theorem neg (p : Related C r a b) : Related C r (notCode a) (notCode b) :=
  ⟨p.both.neg,p.sourceSelf.not,p.targetSelf.not,p.targetAbsent.not⟩

theorem imp (p : Related C r a b) (q : Related C r c d) :
    Related C r (arrow a c) (arrow b d) :=
  ⟨p.both.imp q.both,p.sourceSelf.arrow q.sourceSelf,
    p.targetSelf.arrow q.targetSelf,p.targetAbsent.arrow q.targetAbsent⟩

theorem conj (p : Related C r a b) (q : Related C r c d) :
    Related C r (andCode a c) (andCode b d) :=
  ⟨p.both.conj q.both,p.sourceSelf.conj q.sourceSelf,
    p.targetSelf.conj q.targetSelf,p.targetAbsent.conj q.targetAbsent⟩

theorem all (x : M) (p : Related C r a b) (nc : Named (num r) C)
    (fresh : x ≠ num r) : Related C r (universal x a) (universal x b) :=
  ⟨p.both.all x p.sourceSelf p.targetSelf (nc.2.2 x fresh),
    Self.all x p.sourceSelf,Self.all x p.targetSelf,Absent.all x p.targetAbsent⟩

theorem «exists» (x : M) (p : Related C r a b) (nc : Named (num r) C)
    (fresh : x ≠ num r) :
    Related C r (notCode (universal x (notCode a)))
      (notCode (universal x (notCode b))) :=
  ⟨p.both.«exists» x p.sourceSelf p.targetSelf (nc.2.2 x fresh),
    Self.exists x p.sourceSelf,Self.exists x p.targetSelf,Absent.exists x p.targetAbsent⟩

theorem successor (nc : Named (num r) C) (z : Nat) (hz : z < r) (hz' : z+1 < r)
    (p : Related C r a b) :
    Related C r (Graph.nextValue (num z) a) (Graph.nextValue (num z) b) := by
  have nz : (num z : M) ≠ num r := fun e => (Nat.ne_of_lt hz) (num_inj.mp e)
  have ns : S (num z : M) ≠ num r := by
    rw [← numeral]
    exact fun e => (Nat.ne_of_lt hz') (num_inj.mp e)
  have step : Related C r (Graph.succZ (S (num z)) (num z) (S (S (num z))))
      (Graph.succZ (S (num z)) (num z) (S (S (num z)))) :=
    refl nc.1 (successorFormed _ _ _) (successorSelf _ _ _)
      (successorAbsent _ _ _ _ ns nz)
  exact (p.conj step).«exists» (S (num z)) nc ns

theorem binary
    (op : M → M → M → Graph.Z M) (nc : Named (num r) C) (z : Nat)
    (hz1 : z+1 < r) (hz2 : z+2 < r)
    (kernel : Related C r
      (op (S (num z)) (S (S (num z))) (num z) (S (S (S (num z)))))
      (op (S (num z)) (S (S (num z))) (num z) (S (S (S (num z))))))
    (p : Related C r a b) (q : Related C r c d) :
    Related C r (Graph.binaryValue op (num z) a c)
      (Graph.binaryValue op (num z) b d) := by
  have n1 : S (num z : M) ≠ num r := by
    rw [← numeral]
    exact fun e => (Nat.ne_of_lt hz1) (num_inj.mp e)
  have n2 : S (S (num z : M)) ≠ num r := by
    rw [← numeral,← numeral]
    exact fun e => (Nat.ne_of_lt hz2) (num_inj.mp e)
  exact ((p.conj (q.conj kernel)).«exists» (S (S (num z))) nc n2).«exists»
    (S (num z)) nc n1

end Related

theorem addKernel {C : M} {r : Nat} (nc : Named (num r) C)
    (x y z i : Nat) (hx : x < r) (hy : y < r) (hz : z < r) :
    Related C r (Graph.addZ (num x) (num y) (num z) (num i))
      (Graph.addZ (num x) (num y) (num z) (num i)) := by
  have form : Formed (Graph.addZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.addition]
    exact literalFormed _
  have self : Self (Graph.addZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.addition]
    exact literalSelf _
  exact Related.refl nc.1 form self
    (Scope.additionAbsent x y z i r (Nat.ne_of_lt hx) (Nat.ne_of_lt hy) (Nat.ne_of_lt hz))

theorem mulKernel {C : M} {r : Nat} (nc : Named (num r) C)
    (x y z i : Nat) (hx : x < r) (hy : y < r) (hz : z < r) :
    Related C r (Graph.mulZ (num x) (num y) (num z) (num i))
      (Graph.mulZ (num x) (num y) (num z) (num i)) := by
  have form : Formed (Graph.mulZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.multiplication]
    exact literalFormed _
  have self : Self (Graph.mulZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.multiplication]
    exact literalSelf _
  exact Related.refl nc.1 form self
    (Scope.multiplicationAbsent x y z i r (Nat.ne_of_lt hx) (Nat.ne_of_lt hy) (Nat.ne_of_lt hz))

theorem powKernel {C : M} {r : Nat} (nc : Named (num r) C)
    (x y z i : Nat) (hx : x < r) (hy : y < r) (hz : z < r) :
    Related C r (Graph.powZ (num x) (num y) (num z) (num i))
      (Graph.powZ (num x) (num y) (num z) (num i)) := by
  have form : Formed (Graph.powZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.exponentiation]
    exact literalFormed _
  have self : Self (Graph.powZ (num x) (num y) (num z) (num i) : M) := by
    rw [← Quote.exponentiation]
    exact literalSelf _
  exact Related.refl nc.1 form self
    (Scope.exponentiationAbsent x y z i r (Nat.ne_of_lt hx) (Nat.ne_of_lt hy) (Nat.ne_of_lt hz))

theorem natKernel {C : M} {r : Nat} (nc : Named (num r) C)
    (x i : Nat) (hx : x < r) :
    Related C r (Graph.natZ (num x) (num i)) (Graph.natZ (num x) (num i)) := by
  have form : Formed (Graph.natZ (num x) (num i) : M) := by
    rw [← Quote.natural]
    exact literalFormed _
  have self : Self (Graph.natZ (num x) (num i) : M) := by
    rw [← Quote.natural]
    exact literalSelf _
  exact Related.refl nc.1 form self (Scope.naturalAbsent x i r (Nat.ne_of_lt hx))

#print axioms Related.binary
end LTF.EXPORT.Translation
