import LTF.H6.Tower
import LTF.H6.Extensional

/-! Lower bounds for membership paths at the bottom of the tower.
Only ordinals and internally finite sets occur at height zero. Once a
path starts at a nonordinal, each new label must encode its predecessor
as a bit. This applies also to paths in nonstandard PA models. -/
namespace LTF.H6.Chains
open LTF.A.Model
open Names (domain ord mem)
variable {M : Type} [Ops M]

def NonOrd (x : M) := ∀ i k, x ≠ ord i k

def Route : Nat → M → M → Prop
  | 0, x, z => mem x z
  | n+1, x, z => ∃ y, domain y (num 0) ∧ Route n x y ∧ mem y z

def budget : Nat → M → M
  | 0, z => z
  | n+1, z => Tower.cap (budget n z)

private def scale (v : M) := S (mul (num 2) v)

variable [IsPA M] {x y z t : M}

private theorem scale_le (h : le x y) : le (scale x) (scale y) :=
  add_le_add_right (mul_le_mul_left h _) _

private theorem inBit {s : M} (h : bit s x) : le (pow (num 2) x) s := by
  obtain ⟨q,_,r,_,e⟩ := h
  rw [e]
  exact le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)

private theorem container (a : NonOrd x) (dy : domain y (num 0)) (m : mem x y) :
    NonOrd y ∧ le (pow (num 2) (scale (pow (num 2) x))) y := by
  rcases Names.inspect dy with ⟨i,k,rfl,_⟩|⟨_,_,h⟩|⟨s,rfl,_,_⟩|⟨_,_,h⟩
  · obtain ⟨j,l,e,_⟩ := Names.mem_ord.mp m
    exact (a j l e).elim
  · exact (not_lt_zero _ h).elim
  · refine ⟨fun _ _ => Names.bag_ne_ord,?_⟩
    have b := inBit (Names.mem_bag.mp m)
    exact le_trans (pow_le_pow_two (scale_le b)) (le_mul_of_pos_right _ (zero_lt_succ _))
  · exact (not_lt_zero _ h).elim

private theorem jump (a : NonOrd x) (dy : domain y (num 0)) (m : mem x y) :
    lt (scale (pow (num 2) x)) y :=
  lt_of_lt_of_le (lt_two_pow_self _) (container a dy m).2

theorem climb (a : NonOrd x) (dy : domain y (num 0)) (m : mem x y) : lt x y :=
  lt_trans (lt_two_pow_self _) (lt_of_le_of_lt
    (le_trans (le_mul_of_pos_left zero_lt_two _) (.inl (lt_succ_self _))) (jump a dy m))

theorem endpoint (n : Nat) (a : NonOrd x) (dz : domain z (num 0)) (r : Route n x z) :
    NonOrd z := by
  induction n generalizing z with
  | zero => exact (container a dz r).1
  | succ n ih =>
    obtain ⟨y,dy,q,m⟩ := r
    exact (container (ih dy q) dz m).1

/-- Each two edges surpass a full application of the selector's
doubleton bound, even when the second argument of the pair is large. -/
theorem twoStep (a : NonOrd x) (dy : domain y (num 0)) (dz : domain z (num 0))
    (m : mem x y) (p : mem y z) (h : lt t x) : lt (Tower.cap t) z := by
  have u (v : M) (k : le v (pow (num 2) x)) : lt (scale v) (pow (num 2) y) :=
    lt_of_le_of_lt (scale_le k) (lt_trans (jump a dy m) (lt_two_pow_self _))
  have left := u _ (pow_le_pow_two (le_of_lt h))
  have right := u (S (S t)) (le_trans (add_le_add_right (succ_le_of_lt h) _)
    (succ_le_of_lt (lt_two_pow_self _)))
  have b : lt (add (scale (pow (num 2) t)) (scale (S (S t)))) (scale (pow (num 2) y)) := by
    unfold scale
    rw [two_mul (pow (num 2) y)]
    exact lt_trans (add_lt_add_right left _) (lt_trans (add_lt_add_left right _) (lt_succ_self _))
  apply lt_of_lt_of_le _ (container (container a dy m).1 dz p).2
  apply lt_trans _ (pow_lt_pow_two b)
  rw [pow_add]
  exact mul_lt_mul_of_pos_left (lt_two_pow_self _) (two_pow_pos _)

private theorem initial (c : M) (a : NonOrd x) (dy : domain y (num 0))
    (m : mem x y) (small : lt c x) :
    lt (S (S (add (pair x (num 0)) c))) y := by
  have h := add_lt_add_left (lt_trans small (lt_two_pow_self _)) (pow (num 2) x)
  have k := jump a dy m
  unfold scale at k
  rw [two_mul] at k
  have b := succ_le_of_lt (succ_lt_succ h)
  have eq : pair x (num 0) = pow (num 2) x := by
    rw [pair,mul_zero,S,zero_add,mul_one]
  rw [eq]
  exact lt_of_le_of_lt b k

theorem outgrows (n : Nat) (c : M) (a : NonOrd x) (dz : domain z (num 0))
    (r : Route (n+n) x z) (h : lt c x) :
    lt (budget n (S (S (add (pair x (num 0)) c)))) z := by
  induction n generalizing z with
  | zero => exact initial c a dz r h
  | succ n ih =>
    rw [show n.succ + n.succ = n + n + 1 + 1 by omega] at r
    obtain ⟨y,dy,⟨u,du,q,m⟩,p⟩ := r
    exact twoStep (endpoint (n+n) a du q) dy dz m p (ih du q)

theorem witness (n : Nat) (dx : domain x (num 0)) :
    ∃ z, domain z (num 0) ∧ Route n x z := by
  induction n with
  | zero =>
    obtain ⟨z,dz,g⟩ := Names.doubleton dx dx
    exact ⟨z,dz,(g _).mpr (.inl rfl)⟩
  | succ n ih =>
    obtain ⟨y,dy,q⟩ := ih
    obtain ⟨z,dz,g⟩ := Names.doubleton dy dy
    exact ⟨z,dz,y,dy,q,(g _).mpr (.inl rfl)⟩

/-- A singleton containing a sufficiently large nonzero numeral is a
nonordinal whose label exceeds the requested parameter. -/
theorem large (c : M) : ∃ x, domain x (num 0) ∧ NonOrd x ∧ lt c x := by
  have d := Names.finite_dom (S c) (num 0)
  obtain ⟨x,dx,g⟩ := Names.doubleton d d
  have m := (g _).mpr (.inl rfl)
  have a : NonOrd x := by
    rintro i k rfl
    have eq := (g _).mp (Names.ordinalHasZero m)
    exact succ_ne_zero _ (Names.ord_inj (eq.elim id id)).2.symm
  refine ⟨x,dx,a,?_⟩
  rcases Names.inspect dx with ⟨i,k,e,_⟩|⟨_,_,h⟩|⟨s,rfl,_,_⟩|⟨_,_,h⟩
  · exact (a i k e).elim
  · exact (not_lt_zero _ h).elim
  · have b := Names.bit_lt (Names.mem_bag.mp m)
    have q : lt s (Names.bag s) :=
      lt_of_le_of_lt (le_mul_of_pos_left zero_lt_two _)
        (lt_trans (lt_succ_self _) (fst_lt_pair _ _))
    exact lt_trans (lt_succ_self _) (lt_trans (snd_lt_pair _ _) (lt_trans b q))
  · exact (not_lt_zero _ h).elim

#print axioms outgrows
#print axioms large
end LTF.H6.Chains
