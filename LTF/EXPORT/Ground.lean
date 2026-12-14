import LTF.EXPORT.Catalogue
import LTF.EXPORT.LogicalZF

/-! Compile a finite B proof by following its actual earlier references.
Each ZF origin is constructed by the independent checker. -/
namespace LTF.EXPORT.Ground
open LTF.A.Model
open LTF.B
open LTF.B.Recode
open Logical

variable {M : Type} [Ops M] [IsPA M]

def ZFAxioms : Prop := ∀ z : ZAx, Built (num z.form.code : M)

/-- Every logical axiom is written directly using independent rules.
The scheme case is excluded by the original pure-ZF checker. -/
theorem origin (zf : ZFAxioms (M := M)) {o : Origin} {a : Fm}
    (h : o.read .zf = some a) : Built (num a.code : M) := by
  cases o with
  | k p q =>
    simp only [Origin.read,Option.some.injEq] at h
    subst a
    simp only [codeArrow]
    exact builtK (literalFormed p) (literalFormed q)
  | s p q r =>
    simp only [Origin.read,Option.some.injEq] at h
    subst a
    simp only [codeArrow]
    exact builtS (literalFormed p) (literalFormed q) (literalFormed r)
  | contra p q =>
    simp only [Origin.read,Option.some.injEq] at h
    subst a
    simp only [codeArrow,codeNot]
    exact builtC (literalFormed p) (literalFormed q)
  | inst x y p =>
    by_cases safe : p.safe x y = true
    · simp only [Origin.read,safe,if_true,Option.some.injEq] at h
      subst a
      simp only [codeArrow,codeAll]
      exact builtInst (literalFormed p) (literalFormed (p.sub x y))
        (literalReplaced p x y safe)
    · have no : p.safe x y = false := Bool.eq_false_iff.mpr safe
      simp [Origin.read,no] at h
  | dist x p q =>
    cases fresh : p.free x with
    | false =>
      simp only [Origin.read,fresh,if_false,Option.some.injEq] at h
      subst a
      simp only [codeArrow,codeAll]
      exact builtDist (num x) (literalFormed p) (literalFormed q)
        (literalAbsentAt p x fresh)
    | true => simp [Origin.read,fresh] at h
  | refl x =>
    simp only [Origin.read,Option.some.injEq] at h
    subst a
    rw [codeEqual]
    exact builtRefl (num x)
  | subst x y p =>
    by_cases safe : p.safe x y = true
    · simp only [Origin.read,safe,if_true,Option.some.injEq] at h
      subst a
      simp only [codeArrow,codeEqual]
      exact builtSubst (literalFormed p) (literalFormed (p.sub x y))
        (literalReplaced p x y safe)
    · have no : p.safe x y = false := Bool.eq_false_iff.mpr safe
      simp [Origin.read,no] at h
  | zf z =>
    simp only [Origin.read,Option.some.injEq] at h
    subst a
    exact zf z
  | scheme k => simp [Origin.read] at h

theorem reference (zf : ZFAxioms (M := M)) {p : Tape}
    (ok : scan .zf p = true) :
    ∀ i a, refAt p i = some a → Built (num a.code : M) := by
  induction p with
  | nil =>
    intro i a h
    simp [refAt] at h
  | cons l p ih =>
    rw [scan,Bool.and_eq_true] at ok
    have earlier := ih ok.1
    have here : Built (num l.out.code : M) := by
      obtain ⟨q,r⟩ := l
      cases r with
      | ax o =>
        have ho : o.read .zf = some q := by simpa only [Line.ok,decide_eq_true_eq] using ok.2
        exact origin zf ho
      | mp i j a =>
        have hm : refAt p i = some (Fm.imp a q) ∧ refAt p j = some a := by
          simpa only [Line.ok,decide_eq_true_eq] using ok.2
        have left := earlier i _ hm.1
        rw [codeArrow] at left
        exact builtMP left (earlier j _ hm.2)
      | gen i x a =>
        have hg : refAt p i = some a ∧ q = Fm.all x a := by
          simpa only [Line.ok,decide_eq_true_eq] using ok.2
        rw [hg.2,codeAll]
        exact builtGen (num x) (earlier i a hg.1)
    intro i a h
    cases i with
    | zero =>
      have eqn : l.out = a := by simpa only [refAt,List.getElem?_cons_zero,Option.map_some,
        Option.some.injEq] using h
      exact eqn ▸ here
    | succ i =>
      apply earlier i a
      simpa only [refAt,List.getElem?_cons_succ] using h

theorem compile (zf : ZFAxioms (M := M)) : Catalogue.GroundRows M := by
  intro p a checked
  obtain ⟨valid,last⟩ := check_iff.mp checked
  exact reference zf valid 0 a last

/-- The finite pure-ZF compiler has no remaining axiom-conversion input. -/
theorem closedRows : Catalogue.GroundRows M := compile Logical.zfAxioms

#check origin
#check compile
#check closedRows
#print axioms compile
#print axioms closedRows
end LTF.EXPORT.Ground
