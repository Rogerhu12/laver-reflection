import LTF.B.FromTape.Numerals
import LTF.A.DefTerm
import LTF.I.ReferenceRun
import LTF.LA2.Checker

/-! Two alternating numeral slots, indexed by a PA element. The induction
in this file is on the actual iteration in Raw.instanceCode. Each of the
two invariants may depend on both the index and the emitted formula. -/
namespace LTF.TOPBACK
open LTF.A.Model LTF.B.HeadCheck
open LTF.LA2.Checker (arrow quant opposite)
variable {M : Type} [Ops M]

open LTF.B.FromTape (Reach reach_def)
open LTF.B.FromTape.Scan
open LTF.B.Raw.ZACode (packA nextPair pairAt)

def bind (i a b : M) := opposite (quant i (arrow a (opposite b)))
def advance (i j : Nat) (a : M) := bind (num i) a (num (B.succAt i j).code)
def goal (a : M) := bind (num 0) a (num B.embedding.body.code)

structure Driver (P Q : M → M → Prop) : Prop where
  first : Definable₂ P
  second : Definable₂ Q
  zero₀ : P (num 0) (num (B.nm 0 0).code)
  zero₁ : Q (num 0) (num (B.nm 0 1).code)
  step₀ : ∀ k a, Q k a → P (S k) (advance 1 0 a)
  step₁ : ∀ k a, P k a → Q (S k) (advance 0 1 a)

namespace Driver
variable {P Q : M → M → Prop} {m u : M}

private def start : M := pair (num (B.nm 0 0).code) (num (B.nm 0 1).code)
private def step := nextPair.comp B.Raw.A.id.tl.tl

private theorem write {p q : B.Raw.A} {x a b : M} (i : Nat)
    (ha : Runs p x a) (hb : Runs q x b) : Runs (packA i p q) x (bind (num i) a b) :=
  LTF.B.FromTape.Logical.one 2 (LTF.B.FromTape.Logical.two 4 (litRun i _)
    (LTF.B.FromTape.Logical.two 3 ha (LTF.B.FromTape.Logical.one 2 hb)))

private theorem tick (x k a b : M) :
    Runs step (pair x (pair k (pair a b))) (pair (advance 1 0 b) (advance 0 1 a)) := by
  have d := idRun (pair a b)
  have arg := tlRun (tlRun (idRun (pair x (pair k (pair a b)))))
  exact compRun arg (pairRun
    (write 1 (tlRun d) (litRun (B.succAt 1 0).code _))
    (write 0 (hdRun d) (litRun (B.succAt 0 1).code _)))

private def Loop (P Q : M → M → Prop) (m k : M) :=
  ∃ a b, Reach step m start k (pair a b) ∧ P k a ∧ Q k b

variable (R : Driver P Q)
include R

private theorem loopDef (m : M) : Definable (Loop P Q m) := by
  unfold Definable Loop
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ (reach_def step m start) (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
    (dp_and (app₂ R.first (dt_var 2) (dt_var 1)) (app₂ R.second (dt_var 2) (dt_var 0)))

variable [IsPA M]

theorem produce (m : M) :
    ∃ a, Runs (B.Raw.instanceCode B.embedding) m (goal a) ∧ P m a := by
  have h : Loop P Q m m := by
    apply induction_on m (R.loopDef m)
    · exact ⟨num (B.nm 0 0).code,num (B.nm 0 1).code,fun _ hs => hs.1,R.zero₀,R.zero₁⟩
    rintro k ⟨a,b,reach,hp,hq⟩
    exact ⟨advance 1 0 b,advance 0 1 a,reach.step (tick m k a b),R.step₀ k b hq,R.step₁ k a hp⟩
  obtain ⟨a,b,reached,hp,_⟩ := h
  have init : Runs (.lit (pairAt 0)) m start := by
    have d := litRun (pairAt 0) m
    rw [pairAt,numCons] at d
    exact d
  have it : Runs (.iter nextPair (.lit (pairAt 0)) .id) m (pair a b) :=
    primRun init (idRun m) reached
  exact ⟨a,write 0 (hdRun it) (litRun B.embedding.body.code m),hp⟩

theorem original (issued : Runs (B.Raw.instanceCode B.embedding) m u) :
    ∃ a, u = goal a ∧ P m a := by
  obtain ⟨a,h,p⟩ := R.produce m
  exact ⟨a,LTF.I.References.runsUnique issued h,p⟩

end Driver

#print axioms Driver.produce
#print axioms Driver.original
end LTF.TOPBACK
