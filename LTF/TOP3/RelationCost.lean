import LTF.TOP3.CommandRelation
import LTF.TOP3.HeightReserve
import LTF.TOP3.RunUnchanged

/-! On the actual formula grammar the entire time needed for
substitution is at most the code of the source formula. This includes
both operands of every implication, and works at internal lengths. -/
namespace LTF.TOP3.Command.Parallel
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Wire (succMono)
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
    {s : M → Sign F} {R : M → W → W → Prop} {E : Parallel F}
    {a b d i : M}

theorem atomFloor (k : Nat) (i j : M) :
    le (num 7) (LTF.H.pack k [i,j]) := by
  have f (x y : M) {z : M} (b : le z y) : le (S (add z z)) (pair x y) := by
    rw [← two_mul,pair]
    exact le_trans (succMono (mul_le_mul_left b _)) (le_mul_of_pos_left (two_pow_pos _) _)
  have a : le (num 1) (pair j (num 0)) := by
    rw [numeral 0]
    exact succ_le_of_lt (snd_lt_pair ..)
  have b : le (num 3) (pair i (pair j (num 0))) := by
    have t := f i _ a
    rw [← num_add,← LTF.A.Model.numeral] at t
    exact t
  have z := f (num k) _ b
  rw [← num_add,← LTF.A.Model.numeral] at z
  exact z

theorem arrowRoom (a b : M) : le (S (S (S (add a b)))) (arrow a b) :=
  le_trans (succMono (heightPair a b)) (succ_le_of_lt (snd_lt_pair ..))

theorem allRoom (x a : M) : le (S (S a)) (quant x a) :=
  le_trans (succMono (succMono (le_add_left _ _)))
    (le_trans (heightPair x a) (le_of_lt (snd_lt_pair ..)))

theorem inductionBound (f : Logic d (Test.top F) s R)
    (expr : Definable (fun z => lt z d → WF z → E.Bound z (s z)))
    (changes : ∀ x, lt x d → E.Updates (R x))
    (eq : ∀ i j, lt (equal i j) d → E.Bound (num 7) (s (equal i j)))
    (mem : ∀ i j, lt (LTF.H.pack 1 [i,j]) d →
      E.Bound (num 7) (s (LTF.H.pack 1 [i,j])))
    (a : M) : lt a d → WF a → E.Bound a (s a) := by
  apply strong_induction_on a expr
  intro z ih h wf
  cases LTF.TOP3.Run.shape wf with
  | eq i j => exact (eq i j h).weaken (atomFloor 0 i j)
  | mem i j => exact (mem i j h).weaken (atomFloor 1 i j)
  | neg x w =>
    have k := Height.negSmall x
    exact ((ih x k (lt_trans k h) w).flip (f.flip h)).weaken (succ_le_of_lt k)
  | imp a b w g =>
    have x := ih a (Height.left a b) (argL h) w
    have y := ih b (Height.right a b) (argR h) g
    exact (x.arrow y (f.imp h)).weaken (arrowRoom a b)
  | all x a w =>
    have y := ih a (Height.sub x a) (subLow h) w
    obtain ⟨_,k⟩ := f.all h
    exact (y.all k (f.change (varLow h)) (changes x (varLow h))).weaken (allRoom x a)

#print axioms inductionBound
end LTF.TOP3.Command.Parallel
