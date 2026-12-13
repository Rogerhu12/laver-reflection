import LT.Period

/-! Self-distributivity, uniqueness, and the two operations on row names. -/

namespace Laver

theorem table_rise {s a : Nat} (ha : a < 2^s) (b : Nat) :
    table s a b = 0 ∨ a < table s a b := by
  unfold table
  rw [Nat.mod_eq_of_lt ha]
  exact op_rise ha b

private theorem ld_bounded (s : Nat) :
    ∀ a, a < 2^s → ∀ b, b < 2^s → ∀ c,
      table s a (table s b c) = table s (table s a b) (table s a c) := by
  refine down (Nat.two_pow_pos s) (P := fun a => ∀ b, b < 2^s → ∀ c,
    table s a (table s b c) = table s (table s a b) (table s a c)) ?_ ?_
  · intro b _ c; simp [Nat.mod_eq_of_lt (table_lt s b c)]
  intro a _ ha ia
  refine down (Nat.two_pow_pos s) (P := fun b => ∀ c,
    table s a (table s b c) = table s (table s a b) (table s a c)) ?_ ?_
  · intro c; simp [Nat.mod_eq_of_lt (table_lt s a c)]
  intro b _ hb ib c
  induction c with
  | zero => simp
  | succ c hc =>
    calc
      _ = table s a (table s (table s b c) (b+1)) := by rw [table_step s b c]
      _ = table s (table s a (table s b c)) (table s a (b+1)) :=
        ib _ (table_lt _ _ _) (table_rise hb c) _
      _ = table s (table s (table s a b) (table s a c)) (table s (table s a b) (a+1)) := by
        rw [hc, table_step s a b]
      _ = table s (table s a b) (table s (table s a c) (a+1)) :=
        (ia _ (table_lt _ _ _) (table_rise ha b) _ (table_lt _ _ _) _).symm
      _ = _ := by rw [table_step s a c]

theorem ld (s a b c : Nat) :
    table s a (table s b c) = table s (table s a b) (table s a c) := by
  simpa only [table_mod_left, table_mod_right] using
    ld_bounded s _ (Nat.mod_lt a (Nat.two_pow_pos s)) _ (Nat.mod_lt b (Nat.two_pow_pos s)) c

/-- A cyclic extension of an operation on the residues modulo 2^s. -/
structure Spec (s : Nat) (mul : Nat → Nat → Nat) : Prop where
  small : ∀ a b, mul a b < 2^s
  left : ∀ a b, mul (a % 2^s) b = mul a b
  right : ∀ a b, mul a (b % 2^s) = mul a b
  one : ∀ a, mul a 1 = (a+1) % 2^s
  distrib : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c)

theorem table_spec (s : Nat) : Spec s (table s) :=
  ⟨table_lt s, table_mod_left s, table_mod_right s, table_one s, ld s⟩

theorem Spec.step {s : Nat} {mul : Nat → Nat → Nat} (h : Spec s mul) (a b : Nat) :
    mul a (b+1) = mul (mul a b) (a+1) := by
  have e := h.distrib a b 1
  rw [h.one, h.one, h.right, h.right] at e
  exact e

theorem Spec.agree {s : Nat} {mul : Nat → Nat → Nat} (h : Spec s mul)
    (a : Nat) (next : ∀ i, mul a i = table s a i → mul a (i+1) = table s a (i+1)) :
    ∀ i, mul a i = table s a i := by
  have pos : ∀ j, mul a (j+1) = table s a (j+1) := by
    intro j
    induction j with
    | zero => rw [h.one, table_one]
    | succ j ih => exact next _ ih
  intro i
  have he : ∀ j, 0 < j → mul a j = table s a j := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact pos j
  have hn := Nat.two_pow_pos s
  have e := he (i+2^s) (by omega)
  rw [← h.right a (i+2^s), ← table_mod_right s a (i+2^s), Nat.add_mod_right,
      h.right, table_mod_right] at e
  exact e

theorem Spec.unique {s : Nat} {mul : Nat → Nat → Nat} (h : Spec s mul) :
    mul = table s := by
  have main : ∀ a, a < 2^s → ∀ i, mul a i = table s a i := by
    refine down (Nat.two_pow_pos s) (P:=fun a => ∀ i, mul a i = table s a i) ?_ ?_
    · apply h.agree
      intro i hi
      rw [h.step, hi, h.one, table_step s 0 i, table_one]
    intro a _ ha ih
    apply h.agree
    intro i hi
    rw [h.step, hi, ih _ (table_lt _ _ _) (table_rise ha i), table_step s a i]
  funext a b
  rw [← h.left a b, main _ (Nat.mod_lt a (Nat.two_pow_pos s)), table_mod_left]

theorem exists_unique (s : Nat) :
    ∃ m, Spec s m ∧ ∀ m', Spec s m' → m' = m :=
  ⟨table s, table_spec s, fun _ h => h.unique⟩

/-- Left multiplication by a is determined by its value on the generator. -/
theorem hom_generator (s : Nat) (f g : Nat → Nat)
    (fc : ∀ b, f (b % 2^s) = f b) (gc : ∀ b, g (b % 2^s) = g b)
    (fh : ∀ b c, f (table s b c) = table s (f b) (f c))
    (gh : ∀ b c, g (table s b c) = table s (g b) (g c))
    (fg : f 1 = g 1) : ∀ b, f b = g b := by
  have aux (i : Nat) : f (i+1) = g (i+1) := by
    induction i with
    | zero => exact fg
    | succ i ih =>
      rw [← fc, ← gc, ← table_one, fh, gh, ih, fg]
  intro b
  have hn := Nat.two_pow_pos s
  have h : ∀ j, 0 < j → f j = g j := by
    intro j hj; cases j with
    | zero => omega
    | succ i => exact aux i
  have e := h (b+2^s) (by omega)
  rw [← fc, ← gc, Nat.add_mod_right, fc, gc] at e
  exact e

/-- Composition is on row *names*, even if two actions on indices coincide. -/
def comp (s a b : Nat) : Nat := (table s a (b+1) + (2^s - 1)) % 2^s

theorem comp_lt (s a b : Nat) : comp s a b < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem comp_table (s a b c : Nat) :
    table s (comp s a b) c = table s a (table s b c) := by
  refine hom_generator s (table s (comp s a b)) (fun x => table s a (table s b x))
    (table_mod_right _ _) ?_ (ld _ _) ?_ ?_ c
  · intro i; rw [table_mod_right]
  · intro i j; rw [ld s b, ld s a]
  · rw [table_one, table_one, table_mod_right, comp, Nat.mod_add_mod, Nat.add_assoc,
        Nat.sub_add_cancel (Nat.two_pow_pos s), Nat.add_mod_right,
        Nat.mod_eq_of_lt (table_lt s a (b+1))]

theorem row_faithful {s a b : Nat} (ha : a < 2^s) (hb : b < 2^s)
    (heq : table s a 1 = table s b 1) : a = b := by
  rw [table_one, table_one] at heq
  by_cases ea : a+1 = 2^s
  · rw [ea, Nat.mod_self] at heq
    by_cases eb : b+1 = 2^s
    · omega
    rw [Nat.mod_eq_of_lt (by omega : b+1 < 2^s)] at heq; omega
  rw [Nat.mod_eq_of_lt (by omega : a+1 < 2^s)] at heq
  by_cases eb : b+1 = 2^s
  · rw [eb, Nat.mod_self] at heq; omega
  rw [Nat.mod_eq_of_lt (by omega : b+1 < 2^s)] at heq; omega

theorem comp_assoc (s a b c : Nat) :
    comp s (comp s a b) c = comp s a (comp s b c) := by
  apply row_faithful (comp_lt _ _ _) (comp_lt _ _ _)
  simp only [comp_table]

theorem comp_zero (s a : Nat) : comp s a 0 = a % 2^s ∧ comp s 0 a = a % 2^s := by
  constructor <;> apply row_faithful (comp_lt _ _ _) (Nat.mod_lt _ (Nat.two_pow_pos _)) <;>
    simp [comp_table, Nat.mod_eq_of_lt (table_lt s a 1)]

theorem comp_intertwine (s a b : Nat) : comp s (table s a b) a = comp s a b := by
  apply row_faithful (comp_lt _ _ _) (comp_lt _ _ _)
  rw [comp_table, comp_table, ld s a b 1]

end Laver
