import LTF.G.Rows
namespace LTF.G.Numerals
variable {α : Type} {r : α → α → Prop}

structure Kit (r : α → α → Prop) where
  zero : α
  empty : ∀ x, ¬ r x zero
  put : α → α → α
  mem_put : ∀ a b x, r x (put a b) ↔ r x a ∨ x = b

noncomputable def ofExists
    (hz : ∃ a, ∀ x, ¬ r x a)
    (ha : ∀ a b, ∃ c, ∀ x, r x c ↔ r x a ∨ x = b) : Kit r where
  zero := Classical.choose hz
  empty := Classical.choose_spec hz
  put a b := Classical.choose (ha a b)
  mem_put a b := Classical.choose_spec (ha a b)

def Numeral (r : α → α → Prop) : Nat → α → Prop
  | 0, v => ∀ x, ¬ r x v
  | n + 1, v => ∃ w, Numeral r n w ∧ ∀ x, r x v ↔ r x w ∨ x = w

/-- No quantifier over external indices occurs in the run predicate. -/
def Run (r : α → α → Prop) (f bound start k dom g : α) : Prop :=
  (∀ t, r t dom ↔ r t k ∨ t = k) ∧
  (∀ p, r p g → ∃ i y, OP r i y p ∧ r i dom ∧ r y bound) ∧
  (∀ i, r i dom → ∃ y, Reads r g i y ∧ ∀ z, Reads r g i z → z = y) ∧
  (∃ i, (∀ t, ¬ r t i) ∧ Reads r g i start) ∧
  (∀ i y, r i k → Reads r g i y →
    ∃ j z, (∀ t, r t j ↔ r t i ∨ t = i) ∧ Reads r g j z ∧ Reads r f y z)

private theorem extendRange (P : Nat → Prop) (n : Nat) :
    ((∃ i, i < n ∧ P i) ∨ P n) ↔ ∃ i, i < n + 1 ∧ P i := by
  constructor
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, h⟩
  · rintro ⟨i, hi, h⟩
    by_cases he : i = n
    · subst i
      exact Or.inr h
    · exact Or.inl ⟨i, by omega, h⟩

namespace Kit
variable (K : Kit r)

def two (a b : α) := K.put (K.put K.zero a) b

theorem double_ok (a b : α) : Double r a b (K.two a b) := by
  intro x
  unfold two
  rw [K.mem_put, K.mem_put]
  exact or_congr ⟨fun d => d.elim (fun e => False.elim (K.empty x e)) id,Or.inr⟩ Iff.rfl

def pair (a b : α) := K.two (K.two a a) (K.two a b)

theorem pair_ok (a b : α) : OP r a b (K.pair a b) :=
  ⟨_,_,K.double_ok a a,K.double_ok a b,K.double_ok _ _⟩

def num : Nat → α
  | 0 => K.zero
  | n + 1 => K.put (num n) (num n)

theorem num_ok (n : Nat) : Numeral r n (K.num n) := by
  induction n with
  | zero => exact K.empty
  | succ n ih => exact ⟨K.num n, ih, K.mem_put _ _⟩

theorem mem_num (n : Nat) (x : α) :
    r x (K.num n) ↔ ∃ i, i < n ∧ x = K.num i := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact False.elim (K.empty x h)
    · rintro ⟨i, hi, _⟩
      omega
  | succ n ih =>
    change r x (K.put (K.num n) (K.num n)) ↔ _
    rw [K.mem_put, ih]
    exact extendRange (fun i => x = K.num i) n

theorem num_irrefl (n : Nat) : ¬ r (K.num n) (K.num n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    obtain ⟨i, hi, he⟩ := (K.mem_num n _).mp h
    apply ih i hi
    rw [← he]
    exact h

theorem num_inj {i j : Nat} (h : K.num i = K.num j) : i = j := by
  have hi : ¬ i < j := fun lt =>
    K.num_irrefl j ((K.mem_num j _).mpr ⟨i, lt, h.symm⟩)
  have hj : ¬ j < i := fun lt =>
    K.num_irrefl i ((K.mem_num i _).mpr ⟨j, lt, h⟩)
  omega

def graph (u : Nat → α) : Nat → α
  | 0 => K.zero
  | n + 1 => K.put (graph u n) (K.pair (K.num n) (u n))

theorem mem_graph (u : Nat → α) (n : Nat) (p : α) :
    r p (K.graph u n) ↔ ∃ i, i < n ∧ p = K.pair (K.num i) (u i) := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact False.elim (K.empty p h)
    · rintro ⟨i, hi, _⟩
      omega
  | succ n ih =>
    change r p (K.put (K.graph u n) (K.pair (K.num n) (u n))) ↔ _
    rw [K.mem_put, ih]
    exact extendRange (fun i => p = K.pair (K.num i) (u i)) n

theorem lookup (u : Nat → α) (n i : Nat) (hi : i < n) (y : α) :
    Reads r (K.graph u n) (K.num i) y ↔ y = u i := by
  constructor
  · rintro ⟨p,h,o⟩
    obtain ⟨j,_,rfl⟩ := (K.mem_graph u n p).mp h
    obtain ⟨hij,hy⟩ := op_unique o (K.pair_ok _ _)
    have e := K.num_inj hij
    subst j
    exact hy
  · rintro rfl
    exact ⟨_,(K.mem_graph u n _).mpr ⟨i,hi,rfl⟩,K.pair_ok _ _⟩

include K in
theorem realize (f bound : α) (u : Nat → α) (m : Nat)
    (hub : ∀ i, i ≤ m → r (u i) bound)
    (step : ∀ i, i < m → Reads r f (u i) (u (i + 1))) :
    ∃ k d g, Numeral r m k ∧ Run r f bound (u 0) k d g := by
  refine ⟨K.num m, K.num (m + 1), K.graph u (m + 1), K.num_ok m,
    K.mem_put (K.num m) (K.num m), ?_, ?_, ?_, ?_⟩
  · intro p h
    obtain ⟨i, hi, rfl⟩ := (K.mem_graph u (m + 1) p).mp h
    exact ⟨K.num i, u i, K.pair_ok _ _, (K.mem_num (m + 1) _).mpr ⟨i, hi, rfl⟩,
      hub i (by omega)⟩
  · intro x hx
    obtain ⟨i, hi, he⟩ := (K.mem_num (m + 1) x).mp hx
    subst x
    exact ⟨u i, (K.lookup u _ i hi _).mpr rfl, fun z hz => (K.lookup u _ i hi z).mp hz⟩
  · exact ⟨K.num 0, K.empty, (K.lookup u (m + 1) 0 (by omega) _).mpr rfl⟩
  · intro x y hx hy
    obtain ⟨i, hi, he⟩ := (K.mem_num m x).mp hx
    subst x
    have ey := (K.lookup u (m + 1) i (by omega) y).mp hy
    subst y
    exact ⟨K.num (i + 1), u (i + 1), K.mem_put (K.num i) (K.num i),
      (K.lookup u (m + 1) (i+1) (by omega) _).mpr rfl, step i hi⟩

#check mem_num
#check lookup
#check realize
#print axioms realize
end Kit
end LTF.G.Numerals
