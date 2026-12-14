import LTF.EXPORT.SharedContexts
import LTF.B.Translate
import LTF.Integration.FixedTape

/-! The finite arithmetic environment has d bound names and one free
parameter. Natural-number predicates use capture-avoiding substitution
even when the name is one of the old template's binders. -/
namespace LTF.EXPORT.Shared.Environment
open LTF.C.Hilbert LTF.C.Hilbert.Formula

def natural (x : Nat) : Formula := fromB ((B.X.natFm 0).subCA 0 x)

def context (r : Nat) : Nat → Formula
  | 0 => natural r
  | d+1 => conj (context r d) (natural d)

theorem naturalOutside (x v : Nat) (different : v ≠ x) :
    (natural x).occurs v = false := by
  unfold natural
  rw [← occurs_toB,roundtrip]
  apply Bool.eq_false_iff.mpr
  intro free
  rw [B.Fm.subCA,B.Fm.free_rename] at free
  obtain ⟨i,hi,he⟩ := free
  by_cases zero : i = 0
  · subst i
    have same : x = v := by simpa [B.Fm.setAt] using he
    exact different same.symm
  · rw [B.ArithGraph.nat0_closed zero] at hi
    contradiction

theorem contextOutside (r v : Nat) (different : v ≠ r) :
    ∀ d, (∀ i, i < d → v ≠ i) → (context r d).occurs v = false
  | 0,_ => naturalOutside r v different
  | d+1,small => by
    have prior := contextOutside r v different d (fun i hi => small i (by omega))
    have last := naturalOutside d v (small d (by omega))
    simp only [context,conj,occurs,prior,last,Bool.false_or]

theorem freshNext (r d : Nat) (different : d ≠ r) :
    (context r d).occurs d = false :=
  contextOutside r d different d (fun _ h => by omega)

def parameter (r : Nat) : (d : Nat) → Tree (imp (context r d) (natural r))
  | 0 => (Seq.self (Γ := []) (natural r)).proof
  | d+1 => by
    have h : Seq [context r (d+1)] (context r (d+1)) := Seq.top
    exact ((Seq.mp.liftTree (parameter r d)).mp h.first).intro.proof

def slot (r : Nat) : (d i : Nat) → i < d → Tree (imp (context r d) (natural i))
  | 0,i,h => False.elim (Nat.not_lt_zero i h)
  | d+1,i,h => by
    have whole : Seq [context r (d+1)] (context r (d+1)) := Seq.top
    by_cases same : i = d
    · subst i
      exact whole.second.intro.proof
    · have earlier : i < d := by omega
      exact ((Seq.mp.liftTree (slot r d i earlier)).mp whole.first).intro.proof

/-- The de Bruijn environment used by Shared.term is read from the
same natural-number context. -/
def argument (r d i : Nat) :
    Tree (imp (context r d) (natural (if i < d then d-1-i else r))) := by
  by_cases old : i < d
  · rw [if_pos old]
    exact slot r d (d-1-i) (by omega)
  · rw [if_neg old]
    exact parameter r d

def extendLeft (r d : Nat) : Tree (imp (context r (d+1)) (context r d)) := by
  have h : Seq [context r (d+1)] (context r (d+1)) := Seq.top
  exact h.first.intro.proof

def extendRight (r d : Nat) : Tree (imp (context r (d+1)) (natural d)) := by
  have h : Seq [context r (d+1)] (context r (d+1)) := Seq.top
  exact h.second.intro.proof

#print axioms naturalOutside
#print axioms argument
#print axioms freshNext
end LTF.EXPORT.Shared.Environment
