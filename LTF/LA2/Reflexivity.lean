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

private theorem seesZero {σ : Fin n → M} {e j x : T}
    (g : Gets (val σ (e n)) (val σ (j n)) (num 0)) (c : val σ (x n) = num 0) :
    sat σ (value e j x n) := by
  intro h
  apply False.elim
  apply h
  apply (sat_read σ (e n) (j n) (x n)).mpr
  rw [c]
  exact g

private theorem admissible (σ : Fin 7 → M) (f : Frame) {u : M} (hu : Zeros u) :
    sat (ext u σ) (assignment (quotient f interior) (slot 7) 8) := by
  intro j x hx
  change sat _ (unary f (Raw.well interior) (slot 9) 10)
  rw [unaryAt]
  apply wellSmall
  exact smallValue (e := slot 7) (j := slot 8) (x := slot 9)
    (σ := ext x (ext j (ext u σ))) hu hx

def diag (x : M) := pair (num 0) (pair x (pair x (num 0)))

private theorem atomicZero (σ : Fin 13 → M) (f : Frame)
    (i : M) (he : Gets (σ 0) i (num 0)) (hc : σ 1 = diag i)
    (hitRoot : mark (σ 2) (σ 1) (σ 0))
    (rule : sat σ (atomic (quotient f interior) (slot 10) (slot 11) (slot 12) 13)) :
    False := by
  let o : M := num 0
  let η := ext o (ext o (ext i (ext i σ)))
  have v : sat η (value (slot 12) (slot 14) (slot 16) 17) := seesZero he rfl
  have w : sat η (value (slot 12) (slot 13) (slot 15) 17) := seesZero he rfl
  have pairOfTests := rule i i o o w v
  have eqTest := ((sat_and ..).mp pairOfTests).1
  have same := ((sat_iff ..).mp (eqTest hc)).mp
    ((signAt η (slot 10 17) (slot 11 17) (slot 12 17)).mpr hitRoot)
  change sat η (binary f (Raw.sim interior) (slot 15) (slot 16) 17) at same
  rw [binaryAt] at same
  exact noSelf _ same

/-- Extract only the atomic root check before choosing the world. -/
private theorem rootRule (σ : Fin 7 → M) (w : World) (u : M)
    (h : sat (ext u σ) (positive w (slot 6) (slot 7) 8)) :
    ∃ ρ : Fin 13 → M, ρ 0 = u ∧ ρ 1 = σ 0 ∧ mark (ρ 2) (ρ 1) (ρ 0) ∧
      sat ρ (atomic w (slot 10) (slot 11) (slot 12) 13) := by
  simp only [positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,sat_ex,sat_and,sat] at h
  obtain ⟨p,s,seen,yes,check⟩ := h (num 0)
  let τ := ext s (ext p (ext (num 0) (ext u σ)))
  have marked := (signAt τ (slot 9 11) (slot 6 11) (slot 7 11)).mp seen
  have atRoot := (signAt τ (slot 10 11) (slot 6 11) (slot 7 11)).mp yes
  let ρ := ext u (ext (σ 0) τ)
  have cells := check (σ 0) u
    ((signAt ρ (slot 9 13) (slot 11 13) (slot 12 13)).mpr marked)
  exact ⟨ρ,rfl,rfl,atRoot,cells.1⟩

theorem refute (σ : Fin 7 → M) {i : M} (hc : σ 0 = diag i) :
    ¬ sat σ Signs.truth := by
  let f := frameAt (slot 4) (slot 3) (N 0) (N 0)
  intro h
  obtain ⟨u,hi,hu⟩ := zeroList i
  obtain ⟨ρ,he,eq,hit,rule⟩ := rootRule σ (quotient f interior) u (h u (admissible σ f hu))
  exact atomicZero ρ f i (he.symm ▸ hi) (eq.trans hc) hit rule

theorem codeEq : (num (B.Fm.eq 0 0).code : M) = diag (num 0) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

def diagonal : Form 7 :=
  (F.Internal.skip Signs.truth).inst
    (B.Internal.nodeT 0 [.var 0,.var 0])

theorem rejectsAll : Proof [] (.neg diagonal) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,diagonal,sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  intro h
  have hs : sat (ext (diag (ρ 0)) (ext (ρ 0) σ)) (F.Internal.skip Signs.truth) := by
    rw [← e]
    exact h
  exact refute _ (i := ρ 0) rfl ((I.sat_skip σ _ _ Signs.truth).mp hs)

/-- The conclusion code is fixed here. No restriction at all is placed
on z, the trial, the index, the tape, the parameters or the block. -/
theorem rejectsRefl : Proof [] (.neg (Signs.truth.inst (.num (B.Fm.eq 0 0).code))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_inst]
  exact refute _ codeEq

#print axioms rejectsAll
#print axioms rejectsRefl
end LTF.LA2
