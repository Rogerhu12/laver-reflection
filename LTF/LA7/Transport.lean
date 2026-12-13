import LTF.Endpoint.Fixed

/-! Remove the zero counter under the list of opened names. Absolute
slots 0 through 4 stay fixed and each later binder moves down by one.
The comparison is syntactic, including all the sign quantifiers. -/
namespace LTF.LA7.Transport
open Laver.Arith
open LaverReflection (T N slot eqn less no arr both iffF plus someF each)
open LTF.Endpoint.Signs
open LTF.F.Internal

abbrev Pred := LaverReflection.F

def erase : (k : Nat) → Laver.Arith.Sub (5+k+1) (5+k)
  | 0 => .plug (.num 0)
  | k+1 => (erase k).up

def Terms (x y : T) := ∀ k : Nat, (x (5+k+1)).sub (erase k) = y (5+k)
def Forms (p q : Pred) := ∀ k : Nat, (p (5+k+1)).sub (erase k) = q (5+k)

private theorem topSlot (n : Nat) : slot n (n+1) = .var 0 := by
  rw [slot, dite_eq_left (Nat.lt_succ_self n)]
  apply congrArg Term.var
  apply Fin.ext
  simp

private theorem nextSlot {i n : Nat} (h : i < n) :
    slot i (n+1) = (slot i n).lift := by
  simp only [slot, dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h), Term.lift]
  apply congrArg Term.var
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

theorem keep (i : Nat) (hi : i < 5) : Terms (slot i) (slot i) := by
  intro k
  induction k with
  | zero =>
    rw [erase, nextSlot hi, B.Internal.plug_term]
  | succ k ih =>
    change (slot i (5+k+1+1)).sub (erase k).up = slot i (5+k+1)
    rw [nextSlot (i := i) (n := 5+k+1) (by omega), B.Internal.up_term, ih,
      nextSlot (i := i) (n := 5+k) (by omega)]

theorem fresh (i : Nat) : Terms (slot (5+i+1)) (slot (5+i)) := by
  intro k
  induction k with
  | zero =>
    simp only [slot, dite_eq_right (show ¬5+i+1 < 5+0+1 by omega),
      dite_eq_right (show ¬5+i < 5+0 by omega), Term.sub]
  | succ k ih =>
    rcases Nat.lt_trichotomy k i with h|h|h
    · simp only [slot, dite_eq_right (show ¬5+i+1 < 5+(k+1)+1 by omega),
        dite_eq_right (show ¬5+i < 5+(k+1) by omega), Term.sub]
    · subst i
      change (slot (5+k+1) (5+k+1+1)).sub (erase k).up = slot (5+k) (5+k+1)
      rw [topSlot, topSlot] <;> rfl
    · change (slot (5+i+1) (5+k+1+1)).sub (erase k).up = slot (5+i) (5+k+1)
      rw [nextSlot (i := 5+i+1) (n := 5+k+1) (by omega), B.Internal.up_term, ih,
        nextSlot (i := 5+i) (n := 5+k) (by omega)]

private theorem two {α β γ : Type} (f : α → β → γ) {a b : α} {u v : β}
    (e : a = b) (g : u = v) : f a u = f b v := by rw [e,g]

theorem lit (i : Nat) : Terms (N i) (N i) := fun _ => rfl
variable {x x' y y' z z' : T} {p p' q q' : Pred}

theorem addT (a : Terms x x') (b : Terms y y') : Terms (plus x y) (plus x' y') :=
  fun k => two Term.add (a k) (b k)

theorem eqF (a : Terms x x') (b : Terms y y') : Forms (eqn x y) (eqn x' y') :=
  fun k => two Form.eq (a k) (b k)

theorem ltF (a : Terms x x') (b : Terms y y') : Forms (less x y) (less x' y') :=
  fun k => two Form.lt (a k) (b k)

theorem negF (h : Forms p p') : Forms (no p) (no p') := fun k => congrArg Form.neg (h k)

theorem impF (h : Forms p p') (g : Forms q q') : Forms (arr p q) (arr p' q') :=
  fun k => two Form.imp (h k) (g k)

theorem andF (h : Forms p p') (g : Forms q q') : Forms (both p q) (both p' q') :=
  fun k => two Form.and (h k) (g k)

theorem biF (h : Forms p p') (g : Forms q q') : Forms (iffF p q) (iffF p' q') :=
  fun k => two Form.iff (h k) (g k)

theorem allF {a b : T → Pred} (h : ∀ u v, Terms u v → Forms (a u) (b v)) :
    Forms (each a) (each b) :=
  fun k => congrArg Form.all (h _ _ (fresh k) (k+1))

theorem exF {a b : T → Pred} (h : ∀ u v, Terms u v → Forms (a u) (b v)) :
    Forms (someF a) (someF b) :=
  fun k => congrArg Form.ex (h _ _ (fresh k) (k+1))

theorem getF (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (Endpoint.Signs.get x y z) (Endpoint.Signs.get x' y' z') := by
  intro k
  unfold Endpoint.Signs.get I.Trial.read
  rw [A.Outer.tri_sub, a k, b k, c k]

theorem hitF (a : Terms x x') (b : Terms y y') (c : Terms z z') :
    Forms (hit x y z) (hit x' y' z') := by
  intro k
  unfold hit Cells.bit
  rw [Paths.get_sub, a k, b k, c k]

theorem oneCode (i : Nat) (a : Terms x x') : Terms (code i [x]) (code i [x']) := by
  intro k
  simp only [code, B.Internal.sub_nodeT, List.map_cons, List.map_nil, a k]

theorem twoCode (i : Nat) (a : Terms x x') (b : Terms y y') :
    Terms (code i [x,y]) (code i [x',y']) := by
  intro k
  simp only [code, B.Internal.sub_nodeT, List.map_cons, List.map_nil, a k, b k]

end LTF.LA7.Transport
