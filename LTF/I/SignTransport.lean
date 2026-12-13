import LTF.Endpoint.Fixed

/-! Inserting a count at level five does not change the uniform name
condition. Variables below level five keep their level. All later
levels, including those introduced by quantifiers, move up by one. -/
namespace LTF.I.Transport
open Laver.Arith
open LaverReflection (T F slot N plus inc both eitherF no arr eqn less iffF each someF)
open Endpoint Endpoint.Signs
open LTF.F.Internal

def ins (n : Nat) : Sub n (n+1) := fun i =>
  .var ⟨if i.val < n-5 then i.val else i.val+1,by split <;> omega⟩

theorem under {n} (h : 5 ≤ n) : (ins n).up = ins (n+1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Term.var 0 = ins (n+1) 0
    unfold ins
    apply congrArg Term.var
    apply Fin.ext
    simp only [Fin.val_zero]
    exact (ite_eq_left (show 0 < n+1-5 by omega)).symm
  · change (ins n j).lift = ins (n+1) j.succ
    unfold ins
    change Term.var (Fin.succ _) = Term.var _
    apply congrArg Term.var
    apply Fin.ext
    simp only [Fin.val_succ]
    split <;> split <;> omega

def ST (n : Nat) (x y : T) : Prop :=
  ∀ k, n ≤ k → (x k).sub (ins k) = y (k+1)

def SF (n : Nat) (p q : F) : Prop := (p n).sub (ins n) = q (n+1)

variable {n : Nat} {x y z a b c : T} {p q r s : F}

theorem ST.more (hx : ST n x y) : ST (n+1) x y :=
  fun k h => hx k (by omega)

theorem low (i : Nat) (hi : i < 5) (hn : 5 ≤ n) : ST n (slot i) (slot i) := by
  intro k hk
  simp only [slot,dite_eq_left (show i < k by omega),dite_eq_left (show i < k+1 by omega),Term.sub,ins]
  apply congrArg Term.var
  apply Fin.ext
  dsimp
  split <;> omega

theorem high (i : Nat) (hi : 5 ≤ i) (hn : i < n) : ST n (slot i) (slot (i+1)) := by
  intro k hk
  simp only [slot,dite_eq_left (show i < k by omega),dite_eq_left (show i+1 < k+1 by omega),Term.sub,ins]
  apply congrArg Term.var
  apply Fin.ext
  dsimp
  split <;> omega

theorem numeral (i : Nat) : ST n (N i) (N i) := fun _ _ => rfl

theorem add (h : ST n x a) (g : ST n y b) : ST n (plus x y) (plus a b) := by
  intro k hk
  unfold plus
  rw [Term.sub,h k hk,g k hk]

theorem eq (h : ST n x a) (g : ST n y b) : SF n (eqn x y) (eqn a b) := by
  unfold SF eqn
  rw [Form.sub,h _ (Nat.le_refl _),g _ (Nat.le_refl _)]

theorem lt (h : ST n x a) (g : ST n y b) : SF n (less x y) (less a b) := by
  unfold SF less
  rw [Form.sub,h _ (Nat.le_refl _),g _ (Nat.le_refl _)]

theorem neg (h : SF n p q) : SF n (no p) (no q) :=
  congrArg Form.neg h

theorem imp (h : SF n p q) (g : SF n r s) : SF n (arr p r) (arr q s) := by
  unfold SF arr
  unfold SF at h g
  rw [Form.sub,h,g]

theorem conj (h : SF n p q) (g : SF n r s) : SF n (both p r) (both q s) := by
  unfold SF both Form.and
  unfold SF at h g
  simp only [Form.sub,h,g]

theorem equiv (h : SF n p q) (g : SF n r s) : SF n (iffF p r) (iffF q s) :=
  conj (imp h g) (imp g h)

theorem all (hn : 5 ≤ n) {u v : T → F}
    (h : SF (n+1) (u (slot n)) (v (slot (n+1)))) : SF n (each u) (each v) := by
  unfold SF each
  rw [Form.sub,under hn]
  exact congrArg Form.all h

theorem ex (hn : 5 ≤ n) {u v : T → F}
    (h : SF (n+1) (u (slot n)) (v (slot (n+1)))) : SF n (someF u) (someF v) := by
  unfold SF someF Form.ex
  rw [Form.sub,Form.sub,under hn,Form.sub]
  exact congrArg Form.neg (congrArg Form.all (congrArg Form.neg h))

theorem read (h : ST n x a) (g : ST n y b) (f : ST n z c) :
    SF n (get x y z) (get a b c) := by
  unfold SF Signs.get Trial.read
  rw [A.Outer.tri_sub,h _ (Nat.le_refl _),g _ (Nat.le_refl _),f _ (Nat.le_refl _)]

theorem mark (h : ST n x a) (g : ST n y b) (f : ST n z c) :
    SF n (hit x y z) (hit a b c) := by
  unfold SF hit Cells.bit
  rw [Paths.get_sub,h _ (Nat.le_refl _),g _ (Nat.le_refl _),f _ (Nat.le_refl _)]

theorem valAt (hn : 5 ≤ n) (h : ST n x a) (g : ST n y b) (f : ST n z c) :
    SF n (value x y z) (value a b c) :=
  imp (neg (read h g f)) (conj (neg (ex hn (read h.more g.more (high n hn (by omega)))))
    (eq f (numeral 1)))

theorem updateAt (hn : 5 ≤ n) (h : ST n x a) (g : ST n y b) (f : ST n z c)
    {v w : T} (l : ST n v w) : SF n (update x y z v) (update a b c w) := by
  apply conj (valAt hn l g f)
  apply all hn
  have j := high (n := n+1) n hn (by omega)
  apply imp (neg (eq j g.more))
  apply all (by omega)
  have i := high (n := n+2) (n+1) (by omega) (by omega)
  exact imp (valAt (by omega) h.more.more j.more i)
    (valAt (by omega) l.more.more j.more i)

end LTF.I.Transport
