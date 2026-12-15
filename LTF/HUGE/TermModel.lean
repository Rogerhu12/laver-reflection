import LTF.HUGE.Diagram

/-! Quotient the variable names by provable equality in the diagram.
Arbitrarily large representatives allow genuine unrestricted universal
quantification while using only capture-free substitution instances. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (span)

def complexity : Fm → Nat
  | .eq .. | .mem .. => 0
  | .neg a | .all _ a => complexity a + 1
  | .imp a b => complexity a + complexity b + 1

theorem subComplex (a : Fm) (x y : Nat) :
    complexity (a.sub x y) = complexity a := by
  induction a with
  | eq | mem => rfl
  | neg _ ih => simp only [Fm.sub,complexity,ih]
  | imp _ _ ih jh => simp only [Fm.sub,complexity,ih,jh]
  | all z _ ih =>
    by_cases e : z = x <;> simp [Fm.sub,complexity,e,ih]

namespace Diagram
variable {v : Fm → Prop} (d : Diagram v)

def equiv : Setoid Nat where
  r i j := v (.eq i j)
  iseqv := ⟨d.eqRefl,d.eqSymm,d.eqTrans⟩

def Domain := Quotient d.equiv
def cls (i : Nat) : d.Domain := Quotient.mk d.equiv i

theorem cls_eq {i j : Nat} : d.cls i = d.cls j ↔ v (.eq i j) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem largeRep (u : d.Domain) (n : Nat) : ∃ j, n < j ∧ d.cls j = u := by
  refine Quotient.inductionOn u ?_
  intro i
  obtain ⟨j,hi,e⟩ := d.aliasAbove i n
  exact ⟨j,hi,d.cls_eq.mpr e⟩

def member (a b : d.Domain) : Prop :=
  Quotient.lift₂ (fun i j => v (.mem i j))
    (fun _ _ _ _ h k => propext ⟨d.transport h k,
      d.transport (d.eqSymm h) (d.eqSymm k)⟩) a b

/-- The induction is on formula complexity. A fresh substitution
preserves it, even if the resulting Gödel number increases. -/
theorem truth (d : Diagram v) (a : Fm) : v a ↔ Fm.Holds d.member d.cls a := by
  cases a with
  | eq i j => exact (d.cls_eq (i := i) (j := j)).symm
  | mem i j => exact Iff.rfl
  | neg b =>
    rw [d.neg,Fm.Holds]
    exact not_congr (d.truth b)
  | imp b c =>
    rw [d.imp,Fm.Holds]
    exact imp_congr (d.truth b) (d.truth c)
  | all x b =>
    rw [d.all,Fm.Holds]
    have read (y : Nat) (hy : span b ≤ y) :
        v (b.sub x y) ↔ Fm.Holds d.member (Fm.setAt d.cls x (d.cls y)) b :=
      (d.truth (b.sub x y)).trans (Fm.holds_sub (fresh hy x).1)
    constructor
    · intro g u
      obtain ⟨j,hj,rfl⟩ := d.largeRep u (x + span b)
      exact (read j (by omega)).mp (g j (by omega) (by omega))
    exact fun g y _ hy => (read y hy).mpr (g (d.cls y))
termination_by complexity a
decreasing_by all_goals simp only [complexity,subComplex] <;> omega

theorem validAt {a : Fm} (h : Proved a) : Fm.Holds d.member d.cls a :=
  (d.truth a).mp (d.theoremOf h)

end Diagram

theorem counterexample {a : Fm} (h : ¬Proved a) :
    ∃ (v : Fm → Prop) (d : Diagram v), ¬Fm.Holds d.member d.cls a := by
  obtain ⟨v,d,reject⟩ := rejects h
  exact ⟨v,d,fun ok => reject ((d.truth a).mpr ok)⟩

#print axioms Diagram.truth
#print axioms counterexample
end LTF.HUGE.Standard
