import LTF.H6.FreeIntro
import LTF.H6.FreeAtoms
import LTF.H6.Omega
import LTF.H6.Scope

/-!
# The inductive set and each successor selected inside PA

At x outside the displayed ordinal, the negative membership assertion
is sufficient for the implication. At x inside, its unique numeral
index can be nonstandard. We choose and verify its actual successor.
-/
namespace LTF.H6.Free.Infinity
open LTF.A.Model
open Choice (chart negCode)
open Tower (names selector)
open Diagonal (atom Lookup)
open BoolSigns (existsCode conjCode iffCode disjCode)
open Names (ord mem)
variable {M : Type} [Ops M] {i j k l e x : M}

def omegaName : M := ord (num 1) (num 0)

def start (i j l : M) :=
  existsCode j (conjCode (atom 4 l (negCode (atom 1 l j))) (atom 1 j i))

def test (j k l : M) :=
  iffCode (atom 1 l k) (disjCode (atom 1 l j) (atom 0 l j))

def nextPoint (i j k l : M) :=
  existsCode k (conjCode (atom 4 l (test j k l)) (atom 1 k i))

def closure (i j k l : M) :=
  atom 4 j (atom 3 (atom 1 j i) (nextPoint i j k l))

def code (i j k l : M) :=
  existsCode i (conjCode (start i j l) (closure i j k l))

variable [IsPA M]

theorem omegaAllowed (i b e : M) : chart selector i b e omegaName := by
  apply (Tower.eligible ..).mpr
  refine ⟨lt_trans ?_ (Tower.lt_cap _),fun h _ => (Omega.omegaObj h).property⟩
  let z := S (S (add e b))
  have d : le (num 1) (pow (num 2) z) := by
    rw [numeral 0]
    exact succ_le_of_lt (two_pow_pos _)
  exact pair_lt_pair (lt_succ.mpr (mul_le_mul_left d _)) (zero_lt_succ _)

theorem zeroAllowed (j b e : M) :
    chart selector j b e (History.beta (num 0)) := by
  apply (Tower.eligible ..).mpr
  refine ⟨lt_trans ?_ (Tower.lt_cap _),fun _ _ => Names.finite_dom _ _⟩
  rw [History.beta,Names.numeral_label]
  exact pair_lt_pair (zero_lt_succ _) (zero_lt_succ _)

theorem nextAllowed (k b : M) (hx : Lookup e j (History.beta x)) :
    chart selector k b e (History.beta (S x)) := by
  apply (Tower.eligible ..).mpr
  refine ⟨lt_trans ?_ (Tower.lt_cap _),fun _ _ => Names.finite_dom _ _⟩
  have d : lt x (S (S (add e b))) := lt_trans (snd_lt_pair _ _) (Scope.smallLabel b hx)
  rw [History.beta,Names.numeral_label]
  exact pair_lt_pair (zero_lt_succ _)
    (succ_lt_succ (lt_trans d (lt_succ_self _)))

theorem inside (x : M) : mem (History.beta x) omegaName :=
  Names.comparable.mpr (.inl zero_lt_one)

theorem base (h : M) (ij : i ≠ j) (jl : j ≠ l) (hi : Lookup e i omegaName) :
    Positive (names h) (chart selector) (start i j l) e := by
  obtain ⟨v,hv⟩ := Choice.nextExists e j (History.beta (num 0))
  unfold start
  apply Intro.witness (D := names h) (W := chart selector)
    (Names.finite_dom _ _) (zeroAllowed j _ e) hv
  apply Intro.both
  · apply genAt
    intro z _ u hu
    apply Intro.negate
    have hj := hu.1.2 j jl _ hv.1.1
    exact (membership hu.1.1 hj).2.mpr (History.empty z)
  · exact (membership hv.1.1 (hv.1.2 i ij _ hi)).1.mpr (inside _)

theorem step (h : M) (ik : i ≠ k) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (hi : Lookup e i omegaName) (hj : Lookup e j (History.beta x)) :
    Positive (names h) (chart selector) (nextPoint i j k l) e := by
  obtain ⟨v,hv⟩ := Choice.nextExists e k (History.beta (S x))
  unfold nextPoint
  apply Intro.witness (D := names h) (W := chart selector)
    (Names.finite_dom _ _) (nextAllowed k _ hj) hv
  apply Intro.both
  · apply genAt
    intro z _ u hu
    have hj' := hu.1.2 j jl _ (hv.1.2 j jk _ hj)
    have hk := hu.1.2 k kl _ hv.1.1
    have hz := hu.1.1
    apply ofChoice
    unfold test
    exact ((BoolSigns.memRealized hz hk).iff
      ((BoolSigns.memRealized hz hj').disj (BoolSigns.eqRealized hz hj'))).yes
        (History.successor x z)
  · exact (membership hv.1.1 (hv.1.2 i ik _ hi)).1.mpr (inside _)

theorem closed (h : M) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (hi : Lookup e i omegaName) :
    Positive (names h) (chart selector) (closure i j k l) e := by
  unfold closure
  apply genAt
  intro z dz u hu
  have hx := hu.1.1
  have hi' := hu.1.2 i ij _ hi
  by_cases a : mem z omegaName
  · let w : Obj h := ⟨z,dz⟩
    obtain ⟨t,q⟩ := (Omega.omegaRow w).mp a
    have eq : z = History.beta t := q
    rw [eq] at hx
    exact Intro.right (step h ik jk jl kl hi' hx)
  · exact Intro.left ((membership hx hi').2.mpr a)

theorem valid (h : M) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) :
    Valid (names h) (chart selector) (code i j k l) := by
  intro v _
  obtain ⟨u,hu⟩ := Choice.nextExists v i omegaName
  unfold code
  apply Intro.witness (D := names h) (W := chart selector)
    (Omega.omegaObj h).property (omegaAllowed i _ v) hu
  exact Intro.both (base h ij jl hu.1.1) (closed h ij ik jk jl kl hu.1.1)

#print axioms nextAllowed
#print axioms valid
end LTF.H6.Free.Infinity
