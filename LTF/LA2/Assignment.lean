import LTF.LA2.Interior
import LTF.A.AssignmentAccess
import LTF.H.Length

/-! A zero-filled assignment witnessing failure of the equality
axiom. The verification of the root uses the two bit masks at exactly
the same formula and assignment, in arbitrary models of PA. -/
namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

omit [IsPA M] in
private theorem unaryAt (σ : Fin n → M) (f : Frame) (s : Form 9) (x : T) :
    sat σ (unary f s x n) ↔ sat (ext (val σ (x n)) (fun i => val σ (f i n))) s := by
  rw [unary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun e => sat e s)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem dpGets {a i b : (Fin n → M) → M} (ha : DT a) (hi : DT i) (hb : DT b) :
    DP (fun e => Gets (a e) (i e) (b e)) := by
  obtain ⟨l,u⟩ := ha
  obtain ⟨r,v⟩ := hi
  obtain ⟨s,w⟩ := hb
  refine ⟨l ++ (r ++ s), fun ρ h => ?_⟩
  obtain ⟨t,ht⟩ := u ρ h.left
  obtain ⟨j,hj⟩ := v ρ h.right.left
  obtain ⟨z,hz⟩ := w ρ h.right.right
  refine ⟨I.Trial.read t j z, fun e => ?_⟩
  rw [sat_read, ht, hj, hz]

def Zeros (a : M) := ∀ j x, Gets a j x → x = num 0

private theorem prepend {a : M} (h : Zeros a) : Zeros (pair (num 0) a) := by
  intro i x g
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · exact gets_unique g (gets_first _ _)
  obtain ⟨y,_,d⟩ := g
  have e := drops_cons_iff.mp d
  exact h j x ⟨y,lt_of_lt_of_le (snd_lt_pair x y) (lt_succ.mp e.2.1),e⟩

/-- The length of the valuation may itself be nonstandard. -/
theorem zeroList (i : M) : ∃ a, Gets a i (num 0) ∧ Zeros a := by
  apply induction_on (P := fun j => ∃ a, Gets a j (num 0) ∧ Zeros a) i
  · unfold Definable Zeros
    apply dp_ex
    apply dp_and
    · apply dpGets <;> definable
    · apply dp_all
      apply dp_all
      apply dp_imp
      · apply dpGets <;> definable
      · definable
  · exact ⟨_,gets_first _ (num 0),prepend (fun _ _ h => by
      obtain ⟨y,hy,_⟩ := h
      exact (not_lt_zero y hy).elim)⟩
  · rintro j ⟨a,g,h⟩
    exact ⟨_,gets_next (num 0) g,prepend h⟩

private theorem smallValue {σ : Fin n → M} {e j x : T}
    (a : Zeros (val σ (e n))) (h : sat σ (value e j x n)) :
    val σ (x n) = num 0 ∨ val σ (x n) = num 1 := by
  by_cases hit : sat σ (get e j x n)
  · have g := (sat_read σ (e n) (j n) (x n)).mp hit
    exact .inl (a _ _ g)
  · exact .inr ((sat_and ..).mp (h hit)).2

theorem seesZero {σ : Fin n → M} {e j x : T}
    (g : Gets (val σ (e n)) (val σ (j n)) (num 0)) (c : val σ (x n) = num 0) :
    sat σ (value e j x n) := by
  intro h
  apply False.elim
  apply h
  apply (sat_read σ (e n) (j n) (x n)).mpr
  rw [c]
  exact g

theorem admissible (σ : Fin 7 → M) (f : Frame) {u : M} (hu : Zeros u) :
    sat (ext u σ) (assignment (quotient f interior) (slot 7) 8) := by
  intro j x hx
  change sat _ (unary f (Raw.well interior) (slot 9) 10)
  rw [unaryAt]
  apply wellSmall
  exact smallValue (e := slot 7) (j := slot 8) (x := slot 9)
    (σ := ext x (ext j (ext u σ))) hu hx

def diag (x : M) := pair (num 0) (pair x (pair x (num 0)))

#print axioms zeroList
#print axioms admissible
end LTF.LA2
