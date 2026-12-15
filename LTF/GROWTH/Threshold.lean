import LTF.Transfer.Interface
import LTF.A.HoldsCollection
import LTF.E.PAOrbit

/-! The least positive table level is selected in the PA model. The
certificate is the same bounded matrix used by the original LT sentence. -/
namespace LTF.GROWTH
open Laver.Arith (Form PA matrix)
open LaverReflection (T F slot eqn less arr no both each someF everyLt)
open LTF.A.Model hiding slot

/-- Slot 1 is the exponent, slot 0 the table level. -/
def reach : Form 2 := .ex matrix.toForm

theorem periodSentence : LaverReflection.LT = Form.all (.ex reach) :=
  I.Direct.first_return

def atPair (p : Form 2) (x y : T) : F :=
  fun n => p.sub (Fin.cases (y n) (fun _ => x n))

def first : Form 2 :=
  .and reach ((everyLt (slot 1) fun i => no (atPair reach (slot 0) i)) 2)

def qAt := atPair first

def single : Form 0 :=
  (each fun k => someF fun s => both (qAt k s)
    (each fun t => arr (qAt k t) (eqn t s))) 0

variable {M : Type} [Ops M] {n : Nat}

def Hit (k s : M) := sat (ext s (ext k Fin.elim0)) reach

def Least (k s : M) := Hit k s ∧ ∀ i, lt i s → ¬ Hit k i

theorem atPair_iff (p : Form 2) (e : Fin n → M) (x y : T) :
    sat e (atPair p x y n) ↔
      sat (ext (val e (y n)) (ext (val e (x n)) Fin.elim0)) p := by
  unfold atPair
  rw [sat_sub]
  have env : (fun i : Fin 2 => val e (Fin.cases (y n) (fun _ : Fin 1 => x n) i)) =
      ext (val e (y n)) (ext (val e (x n)) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun v => Fin.elim0 v) j
      rfl
  rw [env]

theorem qAt_iff (e : Fin n → M) (x y : T) :
    sat e (qAt x y n) ↔ Least (val e (x n)) (val e (y n)) := by
  rw [qAt, atPair_iff, first, sat_and]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro i
  change (lt i (val e (y n)) → ¬sat (ext i (ext (val e (y n)) (ext (val e (x n)) Fin.elim0)))
    (atPair reach (slot 0) (slot 2) 3)) ↔ _
  rw [atPair_iff]
  exact Iff.rfl

theorem hit_def (k : M) : Definable (Hit k) := by
  apply Cutoff.dp_sat reach (fun e : Fin 1 → M => ext (e 0) (ext k Fin.elim0))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  · refine Fin.cases ?_ (fun v => Fin.elim0 v) j
    exact dt_const k

variable [IsPA M]

theorem Least.unique {k s t : M} (hs : Least k s) (ht : Least k t) : s = t :=
  le_antisymm (le_of_not_lt (fun h => hs.2 t h ht.1))
    (le_of_not_lt (fun h => ht.2 s h hs.1))

theorem least_of_LT (h : sat (M := M) Fin.elim0 LaverReflection.LT) (k : M) :
    ∃ s, Least k s := by
  rw [periodSentence, sat] at h
  obtain ⟨s,w⟩ := (sat_ex ..).mp (h k)
  exact E.Coded.PAQuery.least_hit (hit_def k) (b := s) w

/-- LT proves totality and single-valuedness of the threshold graph. -/
theorem threshold : PA (.imp LaverReflection.LT single) := by
  apply completeness
  intro A _ _ h k
  obtain ⟨s,hs⟩ := least_of_LT h k
  apply (sat_ex ..).mpr
  refine ⟨s,(sat_and ..).mpr ⟨(qAt_iff (ext s (ext k Fin.elim0)) (slot 0) (slot 1)).mpr hs,?_⟩⟩
  intro t ht
  exact Least.unique ((qAt_iff (ext t (ext s (ext k Fin.elim0))) (slot 0) (slot 2)).mp ht) hs

#print axioms threshold
end LTF.GROWTH
