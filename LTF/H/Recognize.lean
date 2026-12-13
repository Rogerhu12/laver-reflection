import LTF.A.SubInterpret

/-! # Formation in an arbitrary model of PA

Propagate membership in each closed pair of test sets along the tape.
This avoids decoding an internal code as an externally finite syntax tree. -/
namespace LTF.H
open LTF.A (Tm formG)
open LTF.A.Model hiding Closed

variable {M : Type} [Ops M] {n : Nat}

def TermStep (s c a x y : M) : Prop :=
  c = node 1 (num 0) (num 0) ∨ (lt x a ∧ c = node 0 x (num 0)) ∨
  (mark s x a ∧ (c = node 2 x (num 0) ∨
    (mark s y a ∧ (c = node 3 x y ∨ c = node 4 x y ∨ c = node 5 x y))))

def MatrixStep (s u c a x y : M) : Prop :=
  c = node 10 (num 0) (num 0) ∨
  ((mark s x a ∧ mark s y a) ∧ (c = node 6 x y ∨ c = node 7 x y)) ∨
  ((mark u x a ∧ mark u y a) ∧ (c = node 8 x y ∨ c = node 9 x y)) ∨
  ((mark s x a ∧ mark u y (S a)) ∧ (c = node 11 x y ∨ c = node 12 x y))

def Closed (B s u : M) : Prop :=
  ∀ c, lt c B → ∀ a, lt a B → lt (add c a) B → ∀ x, lt x c → ∀ y, lt y c →
    (TermStep s c a x y → mark s c a) ∧ (MatrixStep s u c a x y → mark u c a)

def Recognized (B p a : M) : Prop :=
  ∀ s, lt s (pow (num 2) (pair B B)) → ∀ u, lt u (pow (num 2) (pair B B)) →
    Closed B s u → mark u p a

variable [IsPA M]

private theorem bv_termStep (e : Fin n → M) (s c a x y : Tm n) :
    bv e (A.Formation.termStepG s c a x y) ↔
      TermStep (tv e s) (tv e c) (tv e a) (tv e x) (tv e y) := by
  simp only [A.Formation.termStepG, TermStep, bv_or, bv_conj, bv_mark, bv_eq,
    bv_lt, tv_zero, tv_node]

private theorem bv_matrixStep (e : Fin n → M) (s u c a x y : Tm n) :
    bv e (A.Formation.bdStepG s u c a x y) ↔
      MatrixStep (tv e s) (tv e u) (tv e c) (tv e a) (tv e x) (tv e y) := by
  simp only [A.Formation.bdStepG, MatrixStep, bv_or, bv_conj, bv_mark, bv_eq,
    tv_succ, tv_zero, tv_node]

theorem bv_closed (e : Fin n → M) (B s u : Tm n) :
    bv e (A.Formation.closedG B s u) ↔ Closed (tv e B) (tv e s) (tv e u) := by
  simp only [A.Formation.closedG, Closed, bv_all, bv_imp, bv_conj, bv_lt, bv_mark,
    bv_termStep, bv_matrixStep, tv_var, tv_add, tv_wk]
  rfl

theorem bv_recognized (e : Fin n → M) (B p a : Tm n) :
    bv e (A.Formation.recognizedG B p a) ↔ Recognized (tv e B) (tv e p) (tv e a) := by
  simp only [A.Formation.recognizedG, Recognized, bv_all, bv_imp, bv_closed,
    bv_mark, tv_pow, tv_num, tv_pair, tv_var, tv_wk]
  rfl

theorem formed_iff (b l : M) : Formed b l ↔
    ∃ k, lt k b ∧ ∃ p, lt p b ∧ b = pair k p ∧ Recognized (add (add b b) l) p (add l k) := by
  let e : Fin 2 → M := ext b (ext l Fin.elim0)
  change Formed (tv e (.var 0)) (tv e (.var 1)) ↔ _
  rw [← bv_formG]
  simp only [formG, bv_ex, bv_conj, bv_eq, bv_recognized, tv_pair, tv_add, tv_wk, tv_var]
  rfl

/-- The bound in the syntax test covers the matrix and its initial arity. -/
theorem formed_of {k p l : M}
    (h : ∀ B s u : M, Closed B s u → lt (add p (add l k)) B → mark u p (add l k)) :
    Formed (pair k p) l := by
  have hk := fst_lt_pair k p
  have hp := snd_lt_pair k p
  refine (formed_iff ..).mpr ⟨k, hk, p, hp, rfl, ?_⟩
  intro s _ u _ cl
  apply h _ s u cl
  rw [add_comm l k, ← add_assoc]
  exact add_lt_add_right (lt_trans (add_lt_add_right hp _) (add_lt_add_left hk _)) _

variable {B s u a x y : M} {k : Nat}

private theorem childL (k : Nat) (x y : M) : lt x (node k x y) :=
  lt_trans (fst_lt_pair x y) (snd_lt_pair (num k) (pair x y))

private theorem childR (k : Nat) (x y : M) : lt y (node k x y) :=
  lt_trans (snd_lt_pair x y) (snd_lt_pair (num k) (pair x y))

theorem smallL (h : lt (add (node k x y) a) B) : lt (add x a) B :=
  lt_trans (add_lt_add_right (childL k x y) a) h

theorem smallR (h : lt (add (node k x y) a) B) : lt (add y a) B :=
  lt_trans (add_lt_add_right (childR k x y) a) h

/-- A binder consumes one unit of the strict decrease on the right child. -/
theorem smallBinder (h : lt (add (node k x y) a) B) : lt (add y (S a)) B := by
  rw [add_succ, ← succ_add]
  exact lt_of_le_of_lt (add_le_add_right (succ_le_of_lt (childR k x y)) a) h

private theorem Closed.step (cl : Closed B s u) (h : lt (add (node k x y) a) B) :
    (TermStep s (node k x y) a x y → mark s (node k x y) a) ∧
    (MatrixStep s u (node k x y) a x y → mark u (node k x y) a) :=
  cl _ (lt_of_le_of_lt (le_add_right _ _) h) _ (lt_of_le_of_lt (le_add_left _ _) h)
    h _ (childL ..) _ (childR ..)

theorem Closed.zero (cl : Closed B s u) (h : lt (add (node 1 (num 0) (num 0)) a) B) :
    mark s (node 1 (num 0) (num 0)) a :=
  (cl.step h).1 (.inl rfl)

theorem Closed.var (cl : Closed B s u) (h : lt (add (node 0 x (num 0)) a) B)
    (hi : lt x a) : mark s (node 0 x (num 0)) a :=
  (cl.step h).1 (.inr (.inl ⟨hi, rfl⟩))

theorem Closed.succ (cl : Closed B s u) (h : lt (add (node 2 x (num 0)) a) B)
    (hx : mark s x a) : mark s (node 2 x (num 0)) a :=
  (cl.step h).1 (.inr (.inr ⟨hx, .inl rfl⟩))

theorem Closed.bot (cl : Closed B s u) (h : lt (add (node 10 (num 0) (num 0)) a) B) :
    mark u (node 10 (num 0) (num 0)) a :=
  (cl.step h).2 (.inl rfl)

theorem Closed.op (cl : Closed B s u) (hk : k ∈ [3,4,5]) (h : lt (add (node k x y) a) B)
    (hx : mark s x a) (hy : mark s y a) : mark s (node k x y) a := by
  refine (cl.step h).1 (.inr (.inr ⟨hx, .inr ⟨hy, ?_⟩⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem Closed.atom (cl : Closed B s u) (hk : k ∈ [6,7]) (h : lt (add (node k x y) a) B)
    (hx : mark s x a) (hy : mark s y a) : mark u (node k x y) a := by
  refine (cl.step h).2 (.inr (.inl ⟨⟨hx, hy⟩, ?_⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact hk.imp (fun h' => by rw [h']) (fun h' => by rw [h'])

theorem Closed.logic (cl : Closed B s u) (hk : k ∈ [8,9]) (h : lt (add (node k x y) a) B)
    (hx : mark u x a) (hy : mark u y a) : mark u (node k x y) a := by
  refine (cl.step h).2 (.inr (.inr (.inl ⟨⟨hx, hy⟩, ?_⟩)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact hk.imp (fun h' => by rw [h']) (fun h' => by rw [h'])

theorem Closed.binder (cl : Closed B s u) (hk : k ∈ [11,12]) (h : lt (add (node k x y) a) B)
    (hx : mark s x a) (hy : mark u y (S a)) : mark u (node k x y) a := by
  refine (cl.step h).2 (.inr (.inr (.inr ⟨⟨hx, hy⟩, ?_⟩)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  exact hk.imp (fun h' => by rw [h']) (fun h' => by rw [h'])

end LTF.H
