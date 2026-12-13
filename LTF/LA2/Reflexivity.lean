import LTF.LA2.Interior
import LTF.A.AssignmentAccess

/-! The one-entry assignment witnessing failure of the equality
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

private theorem readSingleton {i x : M} (h : Gets (num 1) i x) : x = num 0 := by
  have one : (num 1 : M) = pair (num 0) (num 0) := num_pair 0 0
  rw [one] at h
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · exact gets_unique h (gets_first _ _)
  · obtain ⟨y,_,d⟩ := h
    have e := drops_cons_iff.mp d
    exact False.elim (not_lt_zero _ (lt_of_lt_of_le (pair_pos x y) (lt_succ.mp e.2.1)))

private theorem smallValue {σ : Fin n → M} {e j x : T}
    (a : val σ (e n) = num 1) (h : sat σ (value e j x n)) :
    val σ (x n) = num 0 ∨ val σ (x n) = num 1 := by
  by_cases hit : sat σ (get e j x n)
  · have g := (sat_read σ (e n) (j n) (x n)).mp hit
    rw [a] at g
    exact .inl (readSingleton g)
  · exact .inr ((sat_and ..).mp (h hit)).2

private theorem seesZero {σ : Fin n → M} {e j x : T}
    (a : val σ (e n) = num 1) (b : val σ (j n) = num 0) (c : val σ (x n) = num 0) :
    sat σ (value e j x n) := by
  intro h
  apply False.elim
  apply h
  rw [get,sat_read,a,b,c]
  have one : (num 1 : M) = pair (num 0) (num 0) := num_pair 0 0
  rw [one]
  exact gets_first _ _

private theorem singleton (σ : Fin 7 → M) (f : Frame) :
    sat (ext (num 1) σ) (assignment (quotient f interior) (slot 7) 8) := by
  intro j x hx
  change sat _ (unary f (Raw.well interior) (slot 9) 10)
  rw [unaryAt]
  apply wellSmall
  exact smallValue (e := slot 7) (j := slot 8) (x := slot 9)
    (σ := ext x (ext j (ext (num 1) σ))) rfl hx

def diag (x : M) := pair (num 0) (pair x (pair x (num 0)))

private theorem atomicZero (σ : Fin 13 → M) (f : Frame)
    (he : σ 0 = num 1) (hc : σ 1 = diag (num 0))
    (hitRoot : mark (σ 2) (σ 1) (σ 0))
    (rule : sat σ (atomic (quotient f interior) (slot 10) (slot 11) (slot 12) 13)) :
    False := by
  let o : M := num 0
  let η := ext o (ext o (ext o (ext o σ)))
  have v (i : T) (h : val η (i 17) = o) : sat η (value (slot 12) i (slot 16) 17) :=
    seesZero he h rfl
  have w : sat η (value (slot 12) (slot 13) (slot 15) 17) := seesZero he rfl rfl
  have pairOfTests := rule o o o o w (v (slot 14) rfl)
  have eqTest := ((sat_and ..).mp pairOfTests).1
  have same := ((sat_iff ..).mp (eqTest hc)).mp
    ((signAt η (slot 10 17) (slot 11 17) (slot 12 17)).mpr hitRoot)
  change sat η (binary f (Raw.sim interior) (slot 15) (slot 16) 17) at same
  rw [binaryAt] at same
  exact noSelf _ same

private theorem noPositive (σ : Fin 7 → M) (hc : σ 0 = diag (num 0)) (f : Frame) :
    ¬ sat (ext (num 1) σ) (positive (quotient f interior) (slot 6) (slot 7) 8) := by
  intro h
  obtain ⟨p,hp⟩ := (sat_ex ..).mp (h (num 0))
  obtain ⟨s,hs⟩ := (sat_ex ..).mp hp
  obtain ⟨seen,rest⟩ := (sat_and ..).mp hs
  obtain ⟨yes,check⟩ := (sat_and ..).mp rest
  let τ := ext s (ext p (ext (num 0) (ext (num 1) σ)))
  have marked := (signAt τ (slot 9 11) (slot 6 11) (slot 7 11)).mp seen
  have atRoot := (signAt τ (slot 10 11) (slot 6 11) (slot 7 11)).mp yes
  let ρ := ext (num 1) (ext (σ 0) τ)
  have cells := check (σ 0) (num 1)
    ((signAt ρ (slot 9 13) (slot 11 13) (slot 12 13)).mpr marked)
  exact atomicZero ρ f rfl hc atRoot ((sat_and ..).mp cells).1

theorem refute (σ : Fin 7 → M) (hc : σ 0 = diag (num 0)) :
    ¬ sat σ Signs.truth := by
  let f := frameAt (slot 4) (slot 3) (N 0) (N 0)
  intro h
  exact noPositive σ hc f (h (num 1) (singleton σ f))

theorem codeEq : (num (B.Fm.eq 0 0).code : M) = diag (num 0) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

/-- The conclusion code is fixed here. No restriction at all is placed
on z, the trial, the index, the tape, the parameters or the block. -/
theorem rejectsRefl : Proof [] (.neg (Signs.truth.inst (.num (B.Fm.eq 0 0).code))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_inst]
  exact refute _ codeEq

#print axioms rejectsRefl
end LTF.LA2
