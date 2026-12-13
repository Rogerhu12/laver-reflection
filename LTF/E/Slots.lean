import LT.Columns

/-! Partial actions on parameters. A row bound is exclusive. -/
namespace LTF.E
open Laver Laver.Columns

structure Row (s h j : Nat) : Prop where
  small : j < 2^s
  fix : Fix s j h

variable {s h j k t v w : Nat} {X Y : Type}

theorem Row.id (hh : h ≤ s) : Row s h 0 :=
  ⟨Nat.two_pow_pos _, fun _ hi => act_zero (by omega)⟩

theorem Row.comp (hk : Row s h k) (hj : Row s h j) : Row s h (Laver.comp s k j) := by
  refine ⟨comp_lt _ _ _, ?_⟩
  intro i hi
  rw [act_comp, hj.fix i hi, hk.fix i hi]

theorem Row.lift (_hk : Row s h k) (hj : Row s h j) (hh : h ≤ s) :
    Row s h (table s k j) :=
  ⟨table_lt _ _ _, fun i hi => fix_lift hh hj.fix k i
    (Nat.lt_of_lt_of_le hi (act_ge hh k))⟩

/-- `push j v x` first applies j and then extends to time v.
Time is encoded by x when needed. No relation or truth predicate is a field. -/
structure Slots (s h : Nat) (X : Type) where
  ok : Nat → X → Prop
  push : Nat → Nat → X → X
  valid : ∀ {t x j v}, ok t x → Row s h j → act s j t ≤ v → v < s → ok v (push j v x)
  unit : ∀ {t x}, ok t x → push 0 t x = x
  mul : ∀ {t x j v k w}, ok t x → Row s h j → act s j t ≤ v → v < s →
    Row s h k → act s k v ≤ w → w < s → push k w (push j v x) = push (comp s k j) w x
  fixed : ∀ {t x j v}, ok t x → Row s h j → Fix s j t → act s j t ≤ v → v < s →
    push j v x = push 0 v x

namespace Slots
variable (P : Slots s h X) {x : X}

theorem extOk (hx : P.ok t x) (hh : h ≤ s) (htv : t ≤ v) (hv : v < s) :
    P.ok v (P.push 0 v x) :=
  P.valid hx (Row.id hh) (by rw [act_zero (by omega : t ≤ s)]; exact htv) hv

theorem afterExt (hx : P.ok t x) (hh : h ≤ s) (htv : t ≤ v) (hv : v < s)
    (hk : Row s h k) (hkw : act s k v ≤ w) (hw : w < s) :
    P.push k w (P.push 0 v x) = P.push k w x := by
  rw [P.mul hx (Row.id hh) (by rw [act_zero (by omega : t ≤ s)]; exact htv) hv hk hkw hw,
    (comp_zero s k).1, Nat.mod_eq_of_lt hk.small]

theorem extend (hx : P.ok t x) (hh : h ≤ s) (hj : Row s h j) (hvj : act s j t ≤ v)
    (hv : v < s) (hvw : v ≤ w) (hw : w < s) :
    P.push 0 w (P.push j v x) = P.push j w x := by
  rw [P.mul hx hj hvj hv (Row.id hh)
    (by rw [act_zero (Nat.le_of_lt hv)]; exact hvw) hw, (comp_zero s j).2, Nat.mod_eq_of_lt hj.small]

def prod (Q : Slots s h Y) : Slots s h (X × Y) where
  ok t p := P.ok t p.1 ∧ Q.ok t p.2
  push j v p := (P.push j v p.1, Q.push j v p.2)
  valid hx hj ht hv := ⟨P.valid hx.1 hj ht hv, Q.valid hx.2 hj ht hv⟩
  unit hx := Prod.ext (P.unit hx.1) (Q.unit hx.2)
  mul hx hj ht hv hk hkw hw := Prod.ext (P.mul hx.1 hj ht hv hk hkw hw)
    (Q.mul hx.2 hj ht hv hk hkw hw)
  fixed hx hj hf ht hv := Prod.ext (P.fixed hx.1 hj hf ht hv) (Q.fixed hx.2 hj hf ht hv)

end Slots
end LTF.E
