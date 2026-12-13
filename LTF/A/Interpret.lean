import LTF.A.Residual
import LTF.A.Eval
import LTF.A.DropModel

/-!
# The arithmetic meaning of the compiled graphs in all PA models

Each equivalence unfolds the actual expression in the outer language.
In particular every finite-set quantifier keeps the bound supplied by
the syntax. All quantified sets are internally coded.
-/
namespace LTF.A.Model
open Laver.Arith (Term)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem tv_pair (e : Fin n → M) (a b : Tm n) :
    tv e (a.pair b) = pair (tv e a) (tv e b) := by
  simp only [Tm.pair, tv_mul, tv_pow, tv_succ, tv_num, pair]

theorem tv_node (e : Fin n → M) (k : Nat) (x y : Tm n) :
    tv e (Formation.nodeG k x y) = node k (tv e x) (tv e y) := by
  simp only [Formation.nodeG, tv_pair, tv_num, node]

omit [IsPA M] in
theorem bv_or (e : Fin n → M) (p q : Bd n) :
    bv e (p.or q) ↔ bv e p ∨ bv e q := by
  simp only [Bd.or, bv_imp, bv_bot]
  exact Classical.or_iff_not_imp_left.symm

theorem bv_bit (e : Fin n → M) (s i : Tm n) :
    bv e (.bit s i) ↔ bit (tv e s) (tv e i) := by
  simp only [Bd.bit, bit, bv_ex, bv_eq, tv_pow, tv_add, tv_pair, tv_succ, tv_wk,
    tv_num, tv_var]
  rfl

theorem bv_mark (e : Fin n → M) (s c a : Tm n) :
    bv e (Formation.markG s c a) ↔ mark (tv e s) (tv e c) (tv e a) := by
  simp only [Formation.markG, bv_bit, tv_pair, mark]

theorem bv_dropClosed (e : Fin n → M) (a s : Tm n) :
    bv e (Drop.closedG a s) ↔ DropClosed (tv e a) (tv e s) := by
  simp only [Drop.closedG, DropClosed, bv_all, bv_imp, bv_conj, bv_lt, bv_bit,
    tv_var, tv_pair, tv_wk, tv_succ, tv_zero, mark]
  rfl

theorem bv_drop (e : Fin n → M) (a i b : Tm n) :
    bv e (dropG a i b) ↔ Drops (tv e a) (tv e i) (tv e b) := by
  simp only [dropG, Drops, bv_all, bv_imp, bv_conj, bv_lt, bv_bit, bv_dropClosed,
    tv_var, tv_pair, tv_wk, tv_succ, tv_pow, tv_num, mark, ext_zero]

theorem bv_get (e : Fin n → M) (a i x : Tm n) :
    bv e (getG a i x) ↔ Gets (tv e a) (tv e i) (tv e x) := by
  simp only [getG, Gets, bv_ex, bv_drop, tv_wk, tv_pair, tv_var, ext_zero]

theorem bv_tStep (e : Fin n → M) (s a c v x y u w : Tm n) :
    bv e (TEval.stepG s a c v x y u w) ↔
      TStep (mark (tv e s)) (tv e a) (tv e c) (tv e v) (tv e x) (tv e y)
        (tv e u) (tv e w) := by
  simp only [TEval.stepG, TStep, bv_or, bv_conj, bv_mark, bv_eq, bv_get,
    tv_node, tv_zero, tv_succ, tv_add, tv_mul, tv_pow]

theorem bv_tClosed (e : Fin n → M) (B s a : Tm n) :
    bv e (TEval.closedG B s a) ↔ TClosed (tv e B) (tv e s) (tv e a) := by
  simp only [TEval.closedG, TClosed, bv_all, bv_imp, bv_tStep, bv_mark, tv_var, tv_wk]
  rfl

theorem bv_tb (e : Fin n → M) (B c a v : Tm n) :
    bv e (TEval.boundedG B c a v) ↔ TB (tv e B) (tv e c) (tv e a) (tv e v) := by
  simp only [TEval.boundedG, TB, bv_lt, bv_conj, bv_all, bv_imp, bv_tClosed, bv_mark,
    tv_pow, tv_num, tv_pair, tv_var, tv_wk, ext_zero]

theorem bv_rule (e : Fin n → M) (B s u c a : Tm n) (p : Bd n) :
    bv e (BEval.ruleG B s u c a p) ↔
      Rule (tv e B) (tv e s) (tv e u) (tv e c) (tv e a) (bv e p) := by
  simp only [BEval.ruleG, Rule, Value, bv_lt, bv_imp, bv_conj, bv_mark,
    iff_iff_implies_and_implies]

theorem bv_atomic (e : Fin n → M) (B s u a x y : Tm n) :
    bv e (BEval.atomicG B s u a x y) ↔
      Atomic (tv e B) (tv e s) (tv e u) (tv e a) (tv e x) (tv e y) := by
  simp only [BEval.atomicG, Atomic, bv_all, bv_conj, bv_imp, bv_rule, bv_tb,
    bv_eq, bv_lt, tv_node, tv_var, tv_wk]
  constructor
  · intro h v w hv hw
    exact h v hv.2.1 w hw.2.1 hv hw
  · intro h v _ w _ hv hw
    exact h v w hv hw

theorem bv_binary (e : Fin n → M) (B s u a x y : Tm n) :
    bv e (BEval.binaryG B s u a x y) ↔
      Binary (tv e B) (tv e s) (tv e u) (tv e a) (tv e x) (tv e y) := by
  simp only [BEval.binaryG, Binary, bv_conj, bv_imp, bv_rule, bv_mark, tv_node]

theorem bv_binder (e : Fin n → M) (B s u a x y : Tm n) :
    bv e (BEval.binderG B s u a x y) ↔
      Binder (tv e B) (tv e s) (tv e u) (tv e a) (tv e x) (tv e y) := by
  simp only [BEval.binderG, Binder, bv_all, bv_ex, bv_imp, bv_conj, bv_lt, bv_mark,
    bv_rule, bv_tb, tv_pair, tv_node, tv_var, tv_wk, tv_succ]
  constructor
  · intro h v hv
    exact h v hv.2.1 hv
  · intro h v _ hv
    exact h v hv

theorem bv_closedG (e : Fin n → M) (B s u : Tm n) :
    bv e (BEval.closedG B s u) ↔ Closed (tv e B) (tv e s) (tv e u) := by
  simp only [BEval.closedG, Closed, bv_all, bv_conj, bv_rule, bv_bot, bv_atomic,
    bv_binary, bv_binder, tv_wk, tv_node, tv_var, tv_zero]
  rfl

theorem bv_boundedG (e : Fin n → M) (B c a : Tm n) :
    bv e (BEval.boundedG B c a) ↔
      lt (tv e c) (tv e B) ∧ lt (tv e a) (tv e B) ∧
      ∀ s, lt s (pow (num 2) (pair (tv e B) (tv e B))) →
      ∀ u, lt u (pow (num 2) (pair (tv e B) (tv e B))) →
        Closed (tv e B) s u → mark s (tv e c) (tv e a) ∧ mark u (tv e c) (tv e a) := by
  simp only [BEval.boundedG, bv_all, bv_lt, bv_conj, bv_imp, bv_mark, bv_closedG,
    tv_pow, tv_num, tv_wk, tv_var, tv_pair]
  rfl

theorem sat_truthBdG (e : Fin n → M) (c a : Tm n) :
    sat e (truthBdG c a).out ↔ Holds (tv e c) (tv e a) := by
  rw [truthBdG, Fm.out, sat_ex]
  apply exists_congr
  intro B
  rw [← bv, bv_boundedG, tv_var, tv_wk, tv_wk, ext_zero]

theorem sat_suffix (e : Fin n → M) (z i a : Term n) :
    sat e (Outer.suffix z i a) ↔ Drops (val e z) (val e i) (val e a) := by
  rw [Outer.suffix, Outer.tri, sat_sub, ← bv, bv_drop]
  rfl

theorem sat_bdTruth (e : Fin n → M) (c z : Term n) :
    sat e (Outer.bdTruth c z) ↔ Holds (val e c) (val e z) := by
  rw [Outer.bdTruth, Outer.bin, sat_sub, sat_truthBdG]
  rfl

theorem drops_two (a z : M) : Drops z (num 2) a ↔ ∃ x y, z = pair y (pair x a) := by
  rw [numeral 1, numeral 0]
  constructor
  · intro h
    obtain ⟨x,_,_,_,_,h'⟩ := drops_pair.mp h
    obtain ⟨y,_,_,_,_,h''⟩ := drops_pair.mp h'
    exact ⟨x,y,(drops_zero.mp h'').symm⟩
  · rintro ⟨x,y,rfl⟩
    exact drops_next _ (drops_next _ (drops_start _))

omit [IsPA M] in
theorem sat_splitTwo (e : Fin n → M) (a z : Term n) :
    sat e (Outer.splitTwo a z) ↔ ∃ x y, val e z = pair y (pair x (val e a)) := by
  simp only [Outer.splitTwo, sat_ex, sat, val_lift, Outer.consT, val]
  rfl

theorem valid_dropTwo : Valid Outer.DropTwo := by
  intro N _ _
  rw [Outer.DropTwo, sat]
  intro a
  rw [sat]
  intro z
  rw [sat_iff, sat_suffix, sat_splitTwo]
  exact drops_two a z

end LTF.A.Model
