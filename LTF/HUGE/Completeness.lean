import LTF.HUGE.TermModel
import LTF.HUGE.Schema

/-! An arbitrary model of pure membership with the stated seven axioms,
the two full schemes and choice. No transitivity, standard integers or
external well-foundedness are imposed on the membership relation. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (span above separation replacement)
open LTF.B.FromTape.Source (Fixed)
open LTF.HUGE.Finite

variable {X : Type} {r : X → X → Prop} {a : Fm}

def TrueIn (r : X → X → Prop) (a : Fm) := ∀ s : Nat → X, Fm.Holds r s a

structure ZFC (r : X → X → Prop) : Prop where
  fixed : ∀ p : Fm, Fixed p.code → TrueIn r p
  separationFor : ∀ p : Fm, TrueIn r (separation p)
  replacementFor : ∀ p : Fm, TrueIn r (replacement p)
  choiceFunction : TrueIn r AC

def Valid (p : Fm) := ∀ (A : Type) (m : A → A → Prop), ZFC m → TrueIn m p

private theorem unwrap {s t : Nat → X} {n : Nat}
    (closed : Fm.Holds r s (wrap a n))
    (same : ∀ i, n ≤ i → a.free i = true → s i = t i) :
    Fm.Holds r t a := by
  induction n generalizing s with
  | zero => exact (Fm.holds_congr a (fun i h => same i (Nat.zero_le i) h)).mp closed
  | succ n ih =>
    rw [wrap,Fm.Holds] at closed
    apply ih (closed (t n))
    intro i hi fi
    by_cases e : i = n
    · simp [Fm.setAt,e]
    simpa only [Fm.setAt,ite_eq_right e] using same i (by omega) fi

namespace Diagram
variable {v : Fm → Prop} (d : Diagram v)

theorem models (h : Proved a) : TrueIn d.member a := by
  intro t
  apply unwrap (d.validAt (wrapProof h (span a)))
  intro i hi fi
  rw [above hi] at fi
  contradiction

theorem zfc : ZFC d.member :=
  ⟨fun _ h => d.models (fixedProof h),fun p => d.models (separate p),
    fun p => d.models (replace p),d.models choice⟩
end Diagram

/-- A counterexample to provability is a genuine set-sized first-order
model, including all parameters of each instance of the two schemes. -/
theorem refutation (h : ¬Proved a) :
    ∃ (A : Type) (m : A → A → Prop) (_ : ZFC m) (s : Nat → A),
      ¬Fm.Holds m s a := by
  obtain ⟨_,d,no⟩ := counterexample h
  exact ⟨d.Domain,d.member,d.zfc,d.cls,no⟩

theorem completeness (h : Valid a) : Proved a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,m,z,s,bad⟩ := refutation no
  exact bad (h A m z s)

theorem seedOfModels (h : Valid seedClaim) : SeedProof :=
  seedProof.mp (completeness h)

theorem collapseOfModels (h : Valid collapseClaim) : CollapseProof :=
  collapseProof.mp (completeness h)

theorem compareOfModels (s : Valid seedClaim) (c : Valid collapseClaim) :
    Laver.Arith.PA (PureEquiv prfHuge Transfer.prfPlus) :=
  Finite.compare (seedOfModels s) (collapseOfModels c)

#print axioms refutation
#print axioms completeness
#print axioms compareOfModels
end LTF.HUGE.Standard
