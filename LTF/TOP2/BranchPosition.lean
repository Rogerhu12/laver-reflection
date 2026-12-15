import LTF.TOP2.BranchClause

/-!
# Arithmetic addresses of the signed clauses

The bound variables form a finite block whose length depends only
on the displayed set formula. The coordinates of this block range
over the entire PA model. The last lemma allows a check on this block
to be used at an arbitrary assignment of names.
-/
namespace LTF.TOP2.Branch.Compile
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.G.UnitPA (pack)
open LabelMatrices (vector val_vector)
variable {M : Type} [Ops M] {n d : Nat}

def entry (tag : Nat) (x y : Term n) := pack (.num tag) (pack x y)

theorem atEntry (σ : Fin n → M) (tag : Nat) (x y : Term n) :
    val σ (entry tag x y) = atom tag (val σ x) (val σ y) := rfl

def pos (p : Fm) (θ : Nat → Term n) : Term n :=
  match p with
  | .eq i j => entry 0 (θ i) (θ j)
  | .mem i j => entry 1 (θ i) (θ j)
  | _ => entry 2 (.num p.code) (vector (fun i : Fin (span p) => θ i.val))

theorem atPos (σ : Fin n → M) (p : Fm) (θ : Nat → Term n) :
    val σ (pos p θ) = address p (fun i => val σ (θ i)) := by
  cases p <;> simp only [pos,address,atEntry,val_vector] <;> rfl

def challenge (a : Term n) := pack (.num 3) a

theorem atChallenge (σ : Fin n → M) (a : Term n) :
    val σ (challenge a) = counter (val σ a) := rfl

theorem atInstance (σ : Fin n → M) (p : Fm) (θ : Nat → Term n) (i : Nat) (a : Term n) :
    val σ (pos p (setAt θ i a)) =
      address p (setAt (fun j => val σ (θ j)) i (val σ a)) := by
  rw [atPos]
  apply congrArg (address p)
  funext j
  by_cases e : j = i <;> simp [setAt,e]

theorem atBound (σ : Fin n → M) (x : M) (p : Fm) (θ : Nat → Term n) (i : Nat) :
    val (ext x σ) (pos p (setAt (fun j => (θ j).lift) i (.var 0))) =
      address p (setAt (fun j => val σ (θ j)) i x) := by
  rw [atInstance]
  simp only [val_lift]
  <;> rfl

theorem congrAddress (p : Fm) {θ η : Nat → M}
    (h : ∀ j, j < span p → θ j = η j) :
    address p θ = address p η := by
  have tail : (fun j : Fin (span p) => θ j.val) = (fun j => η j.val) :=
    funext fun j => h _ j.isLt
  cases p with
  | eq i j | mem i j =>
    simp only [span] at h
    simp only [address,h i (by omega),h j (by omega)]
  | neg p | imp p q | all i p =>
    simp only [address,tail]

theorem congrInstance (p : Fm) (i : Nat) {θ η : Nat → M}
    (h : ∀ j, j < span (.all i p) → θ j = η j) :
    (fun x => address p (setAt θ i x)) = (fun x => address p (setAt η i x)) := by
  funext x
  apply congrAddress
  intro j hj
  have e := h j (by simp only [span]; omega)
  simp only [setAt,e]

def bind : (d : Nat) → Form (10+d) → Form 10
  | 0, p => p
  | d+1, p => bind d (.all p)

theorem atBind (σ : Fin 10 → M) (p : Form (10+d)) :
    sat σ (bind d p) ↔ ∀ v : Fin d → M, sat (join σ v) p := by
  induction d with
  | zero => exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ d ih =>
    rw [bind,ih]
    exact ⟨fun h v => h (fun j => v j.succ) (v 0),fun h v x => h (ext x v)⟩

def arg (d i : Nat) : Term (10+d) :=
  if h : i < d then .var (slot (k := 10) ⟨i,h⟩) else .num 0

def readArgs (σ : Fin 10 → M) (v : Fin d → M) (i : Nat) :=
  val (join σ v) (arg d i)

theorem atArgs (σ : Fin 10 → M) (θ : Nat → M) {P : (Nat → M) → Prop}
    (respect : ∀ η ξ, (∀ j, j < d → η j = ξ j) → (P η ↔ P ξ))
    (h : ∀ v : Fin d → M, P (readArgs σ v)) : P θ := by
  let v : Fin d → M := fun i => θ i.val
  refine (respect (readArgs σ v) θ ?_).mp (h v)
  intro i hi
  rw [readArgs,arg,dif_pos hi]
  exact join_slot σ v ⟨i,hi⟩

#print axioms atPos
#print axioms congrInstance
#print axioms atBind
#print axioms atArgs
end LTF.TOP2.Branch.Compile
