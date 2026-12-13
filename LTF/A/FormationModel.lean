import LTF.A.SubInterpret

/-! # Formation tests in all PA models

The two sets of judgments are model elements. The definition uses
every pair of internally bounded sets closed under the grammar rules,
without any external well-foundedness condition on the codes.
-/
namespace LTF.A.Model.Grammar

variable {M : Type} [Ops M]

def TermStep (s c a x y : M) : Prop :=
  c = node 1 (num 0) (num 0) ∨ (lt x a ∧ c = node 0 x (num 0)) ∨
  (mark s x a ∧ (c = node 2 x (num 0) ∨
    (mark s y a ∧ (c = node 3 x y ∨ c = node 4 x y ∨ c = node 5 x y))))

def BdStep (s u c a x y : M) : Prop :=
  c = node 10 (num 0) (num 0) ∨
  ((mark s x a ∧ mark s y a) ∧ (c = node 6 x y ∨ c = node 7 x y)) ∨
  ((mark u x a ∧ mark u y a) ∧ (c = node 8 x y ∨ c = node 9 x y)) ∨
  ((mark s x a ∧ mark u y (S a)) ∧ (c = node 11 x y ∨ c = node 12 x y))

def Closed (B s u : M) : Prop :=
  ∀ c, lt c B → ∀ a, lt a B → lt (add c a) B → ∀ x, lt x c → ∀ y, lt y c →
    (TermStep s c a x y → mark s c a) ∧ (BdStep s u c a x y → mark u c a)

def Recognized (B p a : M) : Prop :=
  ∀ s, lt s (pow (num 2) (pair B B)) → ∀ u, lt u (pow (num 2) (pair B B)) →
    Closed B s u → mark u p a

variable [IsPA M] {n : Nat}

theorem bv_termStepG (e : Fin n → M) (s c a x y : Tm n) :
    bv e (Formation.termStepG s c a x y) ↔
      TermStep (tv e s) (tv e c) (tv e a) (tv e x) (tv e y) := by
  simp only [Formation.termStepG, TermStep, bv_or, bv_conj, bv_eq,
    bv_lt, bv_mark, tv_node, tv_zero]

theorem bv_bdStepG (e : Fin n → M) (s u c a x y : Tm n) :
    bv e (Formation.bdStepG s u c a x y) ↔
      BdStep (tv e s) (tv e u) (tv e c) (tv e a) (tv e x) (tv e y) := by
  simp only [Formation.bdStepG, BdStep, bv_or, bv_conj, bv_eq,
    bv_mark, tv_node, tv_zero, tv_succ]

theorem bv_grammarClosed (e : Fin n → M) (B s u : Tm n) :
    bv e (Formation.closedG B s u) ↔ Closed (tv e B) (tv e s) (tv e u) := by
  simp only [Formation.closedG, Closed, bv_all, bv_imp, bv_conj, bv_lt, bv_termStepG,
    bv_bdStepG, bv_mark, tv_wk, tv_add, tv_var]
  rfl

theorem bv_recognizedG (e : Fin n → M) (B p a : Tm n) :
    bv e (Formation.recognizedG B p a) ↔ Recognized (tv e B) (tv e p) (tv e a) := by
  simp only [Formation.recognizedG, Recognized, bv_all, bv_imp, bv_grammarClosed,
    bv_mark, tv_var, tv_pow, tv_pair, tv_num, tv_wk]
  rfl

theorem formed_iff {b l : M} :
    Formed b l ↔ ∃ d, lt d b ∧ ∃ p, lt p b ∧ b = pair d p ∧
      Recognized (add (add b b) l) p (add l d) := by
  rw [Formed, Outer.syntaxTest, ← Bd.out_toFm, ← bv]
  simp only [formG, bv_ex, bv_conj, bv_eq, bv_recognizedG, tv_var, tv_wk, tv_pair, tv_add]
  rfl

end LTF.A.Model.Grammar
