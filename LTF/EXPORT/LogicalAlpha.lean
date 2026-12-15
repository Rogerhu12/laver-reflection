import LTF.EXPORT.LogicalLiterals
import LTF.EXPORT.SchemeLogic
import LTF.C.Alpha
import LTF.Integration.FixedTape

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

def formulaCode (p : Formula) : M := num (toB p).code

theorem formulaFormed (p : Formula) : Formed (formulaCode p : M) := literalFormed (toB p)
theorem formulaSelf (p : Formula) : Self (formulaCode p : M) := literalSelf (toB p)

theorem formulaNot (p : Formula) :
    (formulaCode (neg p) : M) = notCode (formulaCode p) := codeNot (toB p)

theorem formulaArrow (p q : Formula) :
    (formulaCode (imp p q) : M) = arrow (formulaCode p) (formulaCode q) :=
  codeArrow (toB p) (toB q)

theorem formulaAll (i : Nat) (p : Formula) :
    (formulaCode (all i p) : M) = universal (num i) (formulaCode p) :=
  codeAll i (toB p)

theorem formulaConj (p q : Formula) :
    (formulaCode (conj p q) : M) = andCode (formulaCode p) (formulaCode q) := by
  rw [conj,formulaNot,formulaArrow,formulaNot] <;> rfl

theorem formulaEx (i : Nat) (p : Formula) :
    (formulaCode (ex i p) : M) = notCode (universal (num i) (notCode (formulaCode p))) := by
  rw [ex,formulaNot,formulaAll,formulaNot]

theorem formulaAbsent (p : Formula) (i : Nat) (h : p.occurs i = false) :
    Absent (formulaCode p : M) (num i) :=
  literalAbsentAt (toB p) i ((occurs_toB i p).trans h)

theorem formulaInstance (p : Formula) (i j : Nat) (safe : p.allowed i j = true) :
    Implies (formulaCode (all i p) : M) (formulaCode (p.change i j)) := by
  have sub := literalReplaced (M := M) (toB p) i j ((allowed_toB i j p).trans safe)
  rw [change_toB] at sub
  refine ⟨formulaFormed _,formulaFormed _,?_⟩
  rw [formulaAll]
  exact builtInst (formulaFormed p) (formulaFormed _) sub

theorem generalizeRight (x : M) {a b : M} (ab : Implies a b) (fresh : Absent a x) :
    Implies a (universal x b) :=
  ⟨ab.1,Formed.all x ab.2.1,
    builtMP (builtDist x ab.1 ab.2.1 fresh) (builtGen x ab.2.2)⟩

private theorem alphaSame {p q : Formula} (e : decide (p = q) = true) :
    Implies (formulaCode p : M) (formulaCode q) := by
  have pq := of_decide_eq_true e
  subst q
  exact Implies.refl (formulaFormed p)

private theorem alphaBinder {p q : Formula} {i j z : Nat}
    (fresh : (all i p).occurs j = false) (aux : (all i p).occurs z = false)
    (safe : p.allowed i z = true) (backSafe : (q.change j z).allowed z j = true)
    (back : (q.change j z).change z j = q)
    (body : Implies (formulaCode (p.change i z) : M) (formulaCode (q.change j z))) :
    Implies (formulaCode (all i p) : M) (formulaCode (all j q)) := by
  have first := (formulaInstance p i z safe).trans body
  have bind := generalizeRight (num z) first (formulaAbsent (all i p) z aux)
  have inst := formulaInstance (M := M) (q.change j z) z j backSafe
  rw [formulaAll,back] at inst
  have last := generalizeRight (num j) (bind.trans inst) (formulaAbsent (all i p) j fresh)
  simpa only [formulaAll] using last

/-- The finite alpha check is interpreted through actual independent
logical rows; it supplies no axiom for either source or target formula. -/
theorem alpha (n : Nat) (p q : Formula) (h : Alpha.check n p q = true) :
    Implies (formulaCode p : M) (formulaCode q) := by
  induction n generalizing p q with
  | zero => exact alphaSame h
  | succ n ih =>
    cases p <;> cases q <;> try exact alphaSame h
    case neg.neg a b =>
      rw [formulaNot,formulaNot]
      exact (ih b a h).neg
    case imp.imp a b c d =>
      have parts := Bool.and_eq_true_iff.mp h
      rw [formulaArrow,formulaArrow]
      exact (ih c a parts.1).imp (ih b d parts.2)
    case all.all i a j b =>
      simp only [Alpha.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
      exact alphaBinder (z := 128+n) h.1.1.1.1.1 h.1.1.1.1.2
        h.1.1.1.2 h.1.1.2 h.1.2 (ih _ _ h.2)

theorem alphaBuilt {p q : Formula} (n : Nat) (h : Alpha.check n p q = true)
    (source : Built (formulaCode p : M)) : Built (formulaCode q : M) :=
  builtMP (alpha (M := M) n p q h).2.2 source

end LTF.EXPORT.Logical
