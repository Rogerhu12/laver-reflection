import LTF.TOP3.FiberDigits

/-! T3-R. Cutting a column at i before applying a row, then cutting
the output at j, has the same result as simply cutting the output
at j when the actual row action sends i to j. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


theorem Rem.self (b : lt x (pow (num 2) i)) : Rem i x x :=
  ⟨b,num 0,by rw [mul_zero,add_zero]⟩

theorem Rem.lower (r : Rem i x u) (t : Rem j x v) (l : le i j) : Rem i v u := by
  obtain ⟨w,q⟩ := remainder i v
  rw [r.unique (t.trans q l)]
  exact q

private theorem atLevel (h : Table s c) (g : Table j t) (l : lt j s)
    (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s))
    (ra : Rem j a x) (rb : Rem j b y) (rz : Rem j z w)
    (e : Entry s c a b z) : Entry j t x y w := by
  rcases zero_or_succ j with rfl|⟨n,rfl⟩
  · have e₀ : (num 1 : M) = num 0 := onlyZero (tableOne g)
    exact (lt_irrefl (num 0 : M) (e₀ ▸ (zero_lt_one (M := M)))).elim
  · exact descend h g (lt_trans (lt_succ_self _) l) ha hb ra rb rz e

private theorem projectLow (h : Table s c) (g : Table j t) (l : lt j s)
    (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s))
    (ra : Rem j a x) (rb : Rem i b y) (rz : Rem j z w)
    (f : Act s c a i j) (e : Entry s c a b z) : Entry j t x y w := by
  rcases weak h ha f with m|rfl
  · obtain ⟨v,rv⟩ := remainder j b
    have ev := atLevel h g l ha hb ra rv rz e
    obtain ⟨ib,u,read,_,⟨q,d⟩,_⟩ := f
    have ru : Rem j u (num 0) := ⟨two_pow_pos _,q,d.trans (zero_add _).symm⟩
    have p := pow_lt_pow_two m
    have ret := atLevel h g l ha (pow_lt_pow_two ib) ra (Rem.self p) ru read
    obtain ⟨z',_,k⟩ := value g ra.1 (lt_trans rb.1 p)
    have bv := rv.1
    obtain ⟨_,r,t'⟩ := rb.lower rv (le_of_lt m)
    rw [add_comm] at t'
    rw [t'] at bv ev
    have a' := shift g ra.1 p ret ⟨r,rfl⟩ bv k
    rw [Digit.unique ev a']
    exact k
  · exact atLevel h g l ha hb ra rb rz e

theorem reduceInput (h : Table s c) (ha : lt a (pow (num 2) s))
    (hb : lt b (pow (num 2) s)) (f : Act s c a i j)
    (rb : Rem i b y) (e : Entry s c a b z) (d : Entry s c a y w)
    (rz : Rem j z u) : Rem j w u := by
  obtain ⟨v,rv⟩ := remainder j w
  rcases zero_or_succ j with rfl|⟨n,rfl⟩
  · rw [(onlyZero rz.1).trans (onlyZero rv.1).symm]
    exact rv
  obtain ⟨_,_,l,_⟩ := f.2
  obtain ⟨t,g⟩ := tableBelow h (lt_trans (lt_succ_self _) l)
  obtain ⟨x,rx⟩ := remainder (S n) a
  have a₁ := projectLow h g l ha hb rx rb rz f e
  have a₂ := projectLow h g l ha (lt_of_le_of_lt rb.below hb) rx (Rem.self rb.1) rv f d
  rw [Digit.unique a₁ a₂]
  exact rv

/-- The same truncated column on both inputs gives the same
truncated entry on both outputs, including nonimage positions. -/
theorem inputCongruence (h : Table s c) (ha : lt a (pow (num 2) s))
    (hb : lt b (pow (num 2) s)) (hx : lt x (pow (num 2) s)) (f : Act s c a i j)
    (rb : Rem i b y) (rx : Rem i x y) (e : Entry s c a b z) (d : Entry s c a x w)
    (rz : Rem j z u) (rw' : Rem j w v) : u = v := by
  obtain ⟨q,_,k⟩ := value h ha (lt_of_le_of_lt rb.below hb)
  exact (reduceInput h ha hb f rb e k rz).unique (reduceInput h ha hx f rx d k rw')

#print axioms reduceInput
#print axioms inputCongruence
end LTF.TOP3.Trial.Binary
