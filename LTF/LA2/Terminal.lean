import LTF.A.AssignmentAccess
import LTF.B.Classify
import LTF.H.Length

/-! Insert the equality test at a real suffix. A terminal singleton
has no smaller nonempty suffix in this same tape, even at a nonstandard
offset. Thus the induction premise at the test is automatic. -/
namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.I.Lines (suffix valid active)

set_option maxRecDepth 4096

def line := B.single (.refl 0) (.eq 0 0)
def tape := B.tapeCode line
def out := (B.Fm.eq 0 0).code

theorem accepted {n : Nat} : Proof ([] : Context n) (B.prfAt (.num tape) (.num out)) := by
  apply B.prf_num
  exact B.Prf_iff.mpr ⟨line,.eq 0 0,rfl,rfl,B.single_correct (o := .refl 0) rfl⟩

variable {M : Type} [Ops M] [IsPA M]

theorem wire : (num tape : M) =
    row (num out) (one 0 (one 5 (num 0))) (num 0) := by
  simp only [tape,line,B.single,B.tapeCode,B.encList,B.Line.code,B.Rule.code,
    B.Origin.code,B.node,id_eq,numCons]
  rfl

theorem suffixAt (σ : Fin 6 → M) (t : M) :
    sat (ext t σ) suffix ↔ ∃ j, Drops (σ 3) j t := by
  simp only [suffix,sat_ex,sat_suffix]
  rfl

theorem scanAt (σ : Fin 6 → M) :
    sat (ext (num out) (ext (num tape) σ)) (B.prfAt (.var 1) (.var 0)) := by
  let η := ext (num out) (ext (num tape) σ)
  exact (I.Lines.prf η (.var 1) (.var 0)).mpr
    ((I.Lines.prf η (.num tape) (.num out)).mp (sound accepted η))

private theorem headPos {x : M} (h : Head x) : x ≠ num 0 := by
  cases h <;> exact nonzero _ _

private theorem later {d i y : M} (h : Drops d i y) (k : M) :
    ∀ u, Drops d (add i k) u → le u y := by
  have dd := drops_def d
  apply induction_on (P := fun l => ∀ u, Drops d (add i l) u → le u y)
    k (by unfold le; definable)
  · rw [add_zero]
    exact fun _ e => .inr (drops_unique e h)
  · intro l ih u e
    rw [add_succ] at e
    obtain ⟨x,_,_,_,_,hx⟩ := drops_pair.mp e
    exact le_trans (le_of_lt (snd_lt_pair x u)) (ih _ hx)

private theorem terminal {d i x : M} (h : Drops d i (pair x (num 0))) :
    Drops d (S i) (num 0) := by
  have hle := lt_succ.mp h.2.1
  have hi := lt_of_lt_of_le (lt_add_of_pos_right i (pair_pos x (num 0))) (drops_budget h)
  exact drops_step hi (lt_of_lt_of_le (fst_lt_pair _ _) hle)
    (lt_of_lt_of_le (pair_pos _ _) hle) hle h

theorem before (σ : Fin 6 → M) (x : M)
    (tail : sat (ext (pair x (num 0)) σ) suffix) (truth : Form 7) :
    sat (ext (pair x (num 0)) σ) (F.Internal.Code.below (valid truth)) := by
  obtain ⟨i,hi⟩ := (suffixAt ..).mp tail
  apply (I.Lines.below_iff ..).mpr
  intro y hy sy c check
  obtain ⟨j,hj⟩ := (suffixAt ..).mp sy
  have hn : y ≠ num 0 :=
    headPos (checkedHead (ext c (ext y σ)) (.var 1) (.var 0) check)
  have leji : le j i := by
    obtain ⟨u,v,hv⟩ := (H.zero_or_pair y).resolve_left hn
    rw [hv] at hj
    exact lt_succ.mp (H.index_lt (terminal hi) hj)
  have bound : le (pair x (num 0)) y := by
    rcases leji with h|rfl
    · obtain ⟨k,hk⟩ := lt_iff_add.mp h
      rw [hk] at hi
      exact later hj (S k) _ hi
    · exact .inr (drops_unique hi hj)
  exact False.elim (not_lt_of_le bound hy)

def endsInRefl : Form 6 := suffix.inst (.num tape)

#print axioms before
#print axioms accepted
end LTF.LA2
