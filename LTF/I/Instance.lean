import LTF.I.Upper
import LTF.I.Block
import LTF.A.TruthEquation

/-!
# Totality of the singleton substitution graph

The input block is standard syntax. Its argument ranges over the entire
model, so the numeral part of the certificate requires induction *in* the
model. The remaining steps follow by recursion on the input syntax.
-/
namespace LTF.I
open A A.Model

namespace Instance

variable {M : Type} [Ops M] {n : Nat}

def key (k x d y : M) := pair k (pair x (pair d y))
def Marked (s k x d y : M) := bit s (key k x d y)

def Two (s : M) (k l r j : Nat) (x d y : M) : Prop :=
  ∃ u v w z, x = node k u v ∧ y = node k w z ∧
    Marked s (num l) u d w ∧ Marked s (num r) v (add d (num j)) z

def Numeral (s x d y : M) : Prop :=
  (x = num 0 ∧ y = node 1 (num 0) (num 0)) ∨
  ∃ i z, x = S i ∧ y = node 2 z (num 0) ∧ Marked s (num 0) i d z

def TermStep (a s x d y : M) : Prop :=
  (∃ i, x = node 0 i (num 0) ∧ ((lt i d ∧ y = x) ∨
    ∃ j z, i = add d j ∧ Gets a j z ∧ Marked s (num 0) z d y)) ∨
  (x = node 1 (num 0) (num 0) ∧ y = x) ∨
  (∃ u v, x = node 2 u (num 0) ∧ y = node 2 v (num 0) ∧ Marked s (num 1) u d v) ∨
  Two s 3 1 1 0 x d y ∨ Two s 4 1 1 0 x d y ∨ Two s 5 1 1 0 x d y

def FormulaStep (s x d y : M) : Prop :=
  (x = node 10 (num 0) (num 0) ∧ y = x) ∨
  Two s 6 1 1 0 x d y ∨ Two s 7 1 1 0 x d y ∨
  Two s 8 2 2 0 x d y ∨ Two s 9 2 2 0 x d y ∨
  Two s 11 1 2 1 x d y ∨ Two s 12 1 2 1 x d y

def Step (a s k x d y : M) : Prop :=
  (k = num 0 ∧ Numeral s x d y) ∨
  (k = num 1 ∧ TermStep a s x d y) ∨
  (k = num 2 ∧ FormulaStep s x d y)

def fm (e : Fin n → M) (p : Fm n) := sat e p.out

section
variable (e : Fin n → M)

theorem fm_conj (p q : Fm n) : fm e (.conj p q) ↔ fm e p ∧ fm e q := sat_and ..
theorem fm_ex (p : Fm (n+1)) : fm e (.ex p) ↔ ∃ x, fm (ext x e) p := sat_ex ..
theorem fm_all (p : Fm (n+1)) : fm e (.all p) ↔ ∀ x, fm (ext x e) p := Iff.rfl
theorem fm_imp (p q : Fm n) : fm e (.imp p q) ↔ (fm e p → fm e q) := Iff.rfl
theorem fm_bot : fm e .bot ↔ False := ⟨fun h => h rfl,False.elim⟩
theorem fm_or (p q : Fm n) : fm e (p.or q) ↔ fm e p ∨ fm e q := by
  simp only [Fm.or, Fm.neg, fm_imp, fm_bot]
  exact Classical.or_iff_not_imp_left.symm
theorem fm_bd (p : Bd n) : fm e p.toFm ↔ bv e p := Iff.rfl
theorem fm_eq (x y : Tm n) : fm e (.eq x y) ↔ tv e x = tv e y := Iff.rfl
theorem fm_lt (x y : Tm n) : fm e (.lt x y) ↔ lt (tv e x) (tv e y) := Iff.rfl

variable [IsPA M]

theorem fm_mark (s k x d y : Tm n) :
    fm e (SG.markG s k x d y) ↔ Marked (tv e s) (tv e k) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.markG, fm_bd, bv_bit, tv_pair, Marked, key]

theorem fm_two (s : Tm n) (k l r j : Nat) (x d y : Tm n) :
    fm e (SG.twoG s k l r j x d y) ↔ Two (tv e s) k l r j (tv e x) (tv e d) (tv e y) := by
  simp only [SG.twoG, Two, fm_ex, fm_conj, fm_eq, fm_mark, tv_node, tv_wk, tv_var,
    tv_num, tv_add]
  rfl

theorem fm_numeral (s x d y : Tm n) :
    fm e (SG.numG s x d y) ↔ Numeral (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.numG, Numeral, fm_or, fm_ex, fm_conj, fm_eq, fm_mark, tv_node, tv_wk,
    tv_var, tv_zero, tv_succ]
  rfl

theorem fm_term (a s x d y : Tm n) :
    fm e (SG.termG a s x d y) ↔ TermStep (tv e a) (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.termG, SG.varG, SG.succG, TermStep, fm_two, fm_or, fm_ex, fm_conj,
    fm_eq, fm_lt, fm_mark, fm_bd, bv_get, tv_node, tv_wk, tv_var, tv_zero, tv_num, tv_add]
  rfl

theorem fm_formula (s x d y : Tm n) :
    fm e (SG.bdG s x d y) ↔ FormulaStep (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.bdG, FormulaStep, fm_two, fm_or, fm_conj, fm_eq, tv_node, tv_zero]

theorem fm_step (a s k x d y : Tm n) :
    fm e (SG.stepG a s k x d y) ↔
      Step (tv e a) (tv e s) (tv e k) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.stepG, Step, fm_or, fm_conj, fm_eq, fm_numeral, fm_term, fm_formula,
    tv_zero, tv_num]

theorem fm_cert (a x d y : Tm n) :
    fm e (SG.certG a x d y) ↔
    ∃ s, (∀ k u i v, Marked s k u i v → Step (tv e a) s k u i v) ∧
      Marked s (num 2) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.certG, SG.validG, fm_ex, fm_all, fm_imp, fm_conj, fm_step,
    fm_mark, tv_num, tv_wk, tv_var]
  rfl

end

/-- A certificate remains usable when merged into a larger derivation.
Every original bit has a justification in every larger support. -/
def Incl (s t : M) := ∀ i, bit s i → bit t i

def Stable (a s : M) :=
  ∀ t, Incl s t → ∀ k x d y, Marked s k x d y → Step a t k x d y

def Cert (a k x d y : M) := ∃ s, Stable a s ∧ Marked s k x d y

variable {a s t k x d y i : M}

theorem Incl.move (h : Incl s t) (v : Marked s k x d y) : Marked t k x d y := h _ v

theorem Incl.trans {r : M} (h : Incl s t) (g : Incl t r) : Incl s r :=
  fun j u => g j (h j u)

theorem Numeral.move (h : Incl s t) (v : Numeral s x d y) : Numeral t x d y := by
  rcases v with h₀ | ⟨i,z,rfl,rfl,h₁⟩
  · exact .inl h₀
  · exact .inr ⟨i,z,rfl,rfl,h.move h₁⟩

variable [IsPA M]

theorem key_inj {l u e v : M} (h : key k x d y = key l u e v) :
    k = l ∧ x = u ∧ d = e ∧ y = v := by
  obtain ⟨hk,hx⟩ := pair_inj h
  obtain ⟨hx,hd⟩ := pair_inj hx
  exact ⟨hk,hx,pair_inj hd⟩

theorem bit_lt (h : bit s i) : lt i s := by
  obtain ⟨q,_,r,_,rfl⟩ := h
  exact lt_of_lt_of_le (fst_lt_pair i q) (le_add_right _ _)

/-- Comprehension for predicates known to vanish outside a bound. -/
theorem support {P : M → Prop} (hp : Definable P) (b : M) (hb : ∀ i, P i → lt i b) :
    ∃ s, ∀ i, bit s i ↔ P i := by
  obtain ⟨s,hs,h⟩ := comprehension hp b
  refine ⟨s, fun i => ⟨fun hi => (h i ?_).mp hi, fun hi => (h i (hb i hi)).mpr hi⟩⟩
  apply Classical.byContradiction
  intro hi'
  apply not_lt_of_le (pow_le_pow_two (le_of_not_lt hi'))
  apply lt_of_le_of_lt _ hs
  obtain ⟨q,_,r,_,rfl⟩ := hi
  exact le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)

theorem insert (s k : M) : ∃ t, ∀ i, bit t i ↔ bit s i ∨ i = k := by
  refine support ?_ (S (add s k)) ?_
  · unfold bit pair S
    definable
  · rintro i (h | rfl)
    · exact lt_succ.mpr (le_trans (le_of_lt (bit_lt h)) (le_add_right _ _))
    · exact lt_succ.mpr (le_add_left _ _)

theorem empty (a : M) : Stable a (num 0) := by
  intro _ _ _ _ _ _ h
  exact False.elim (not_lt_zero _ (bit_lt h))

theorem emit (h : Stable a s) (rule : ∀ t, Incl s t → Step a t k x d y) :
    Cert a k x d y := by
  obtain ⟨t,ht⟩ := insert s (key k x d y)
  have hs : Incl s t := fun j hj => (ht j).mpr (.inl hj)
  refine ⟨t, ?_, (ht _).mpr (.inr rfl)⟩
  intro r hr l u e v hv
  rcases (ht _).mp hv with hu | he
  · exact h r (hs.trans hr) l u e v hu
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := key_inj he
    exact rule r (hs.trans hr)

theorem merge (h : Stable a s) (g : Stable a t) :
    ∃ r, Stable a r ∧ Incl s r ∧ Incl t r := by
  have hd : Definable (fun i => bit s i ∨ bit t i) := by
    unfold bit pair S
    definable
  obtain ⟨r,hr⟩ := support hd (add s t) (by
    rintro i (hi | hi)
    · exact lt_of_lt_of_le (bit_lt hi) (le_add_right _ _)
    · exact lt_of_lt_of_le (bit_lt hi) (le_add_left _ _))
  have hs : Incl s r := fun j hj => (hr j).mpr (.inl hj)
  have ht : Incl t r := fun j hj => (hr j).mpr (.inr hj)
  refine ⟨r, ?_, hs, ht⟩
  intro u hu k x d y hv
  rcases (hr _).mp hv with hl | hl
  · exact h u (hs.trans hu) k x d y hl
  · exact g u (ht.trans hu) k x d y hl

/-- The induction predicate mentions only numeral steps. -/
def Chain (d s : M) :=
  ∀ k x e y, Marked s k x e y → k = num 0 ∧ e = d ∧ Numeral s x d y

def HasNumeral (d x : M) := ∃ y s, Chain d s ∧ Marked s (num 0) x d y

omit [IsPA M] in
set_option maxHeartbeats 1000000 in
theorem hasNumeral_def (d : M) : Definable (HasNumeral d) := by
  unfold HasNumeral Chain Numeral Marked key node bit pair S
  definable

theorem extend (h : Chain d s) (v : Numeral s x d y) : HasNumeral d x := by
  obtain ⟨t,ht⟩ := insert s (key (num 0) x d y)
  have hs : Incl s t := fun j hj => (ht j).mpr (.inl hj)
  refine ⟨y,t,?_,(ht _).mpr (.inr rfl)⟩
  intro l u e w hw
  rcases (ht _).mp hw with hu | he
  · obtain ⟨hk,hj,hv⟩ := h _ _ _ _ hu
    exact ⟨hk,hj,hv.move hs⟩
  · obtain ⟨hk,hu,hj,hw⟩ := key_inj he
    rw [hu,hw]
    exact ⟨hk,hj,v.move hs⟩

theorem numeral_cert (a d x : M) : ∃ y, Cert a (num 0) x d y := by
  have h : HasNumeral d x := by
    apply induction_on x (hasNumeral_def d)
    · exact extend (s := num 0) (fun _ _ _ _ hj => False.elim (not_lt_zero _ (bit_lt hj)))
        (.inl ⟨rfl,rfl⟩)
    · rintro i ⟨z,s,hs,hz⟩
      exact extend hs (.inr ⟨i,z,rfl,rfl,hz⟩)
  obtain ⟨y,s,hs,hy⟩ := h
  refine ⟨y,s,?_,hy⟩
  intro t ht k u e v hv
  obtain ⟨hk,rfl,hv⟩ := hs _ _ _ _ hv
  exact .inl ⟨hk,hv.move ht⟩

def Builds (a : M) (k x d : Nat) := ∃ y, Cert a (num k) (num x) (num d) y

theorem node_code (tag x y : Nat) :
    (num (Code.cons tag (Code.cons x y)) : M) = node tag (num x) (num y) := by
  rw [num_pair, num_pair]
  rfl

/-- Merge the child supports, then mark their parent. The right child
is checked one level deeper exactly for the two bounded binders. -/
theorem binary {kind tag l r u v depth : Nat} (j : Nat)
    (h : Builds a l u depth) (g : Builds a r v (depth + j))
    (rule : ∀ s x d y : M, Two s tag l r j x d y → Step a s (num kind) x d y) :
    Builds a kind (Code.cons tag (Code.cons u v)) depth := by
  obtain ⟨w,s,hs,hw⟩ := h
  obtain ⟨z,t,ht,hz⟩ := g
  rw [num_add] at hz
  obtain ⟨p,hp,hl,hr⟩ := merge hs ht
  refine ⟨node tag w z, emit hp ?_⟩
  intro q hq
  exact rule _ _ _ _ ⟨_,_,w,z,node_code _ _ _,rfl,(hl.trans hq).move hw,(hr.trans hq).move hz⟩

theorem term (b : M) (t : Tm n) (depth : Nat) (hn : n = 1 + depth) :
    Builds (pair b (num 0)) 1 t.code depth := by
  induction t with
  | var i =>
    unfold Builds
    rw [Tm.code, node_code]
    by_cases hi : i.val < depth
    · exact ⟨_,emit (empty _) (fun _ _ => .inr (.inl
        ⟨rfl,.inl ⟨_,rfl,.inl ⟨num_lt.mpr hi,rfl⟩⟩⟩))⟩
    · have hi' : i.val = depth := by omega
      obtain ⟨y,s,hs,hy⟩ := numeral_cert (pair b (num 0)) (num depth) b
      rw [hi']
      exact ⟨y,emit hs (fun _ h => .inr (.inl
        ⟨rfl,.inl ⟨_,rfl,.inr ⟨_,_,(add_zero _).symm,gets_first b _,h.move hy⟩⟩⟩))⟩
  | zero =>
    unfold Builds
    rw [Tm.code, node_code]
    exact ⟨_,emit (empty _) (fun _ _ => .inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩
  | succ t ih =>
    obtain ⟨v,s,hs,hv⟩ := ih
    unfold Builds
    rw [Tm.code, node_code]
    exact ⟨_,emit hs (fun _ h => .inr (.inl
      ⟨rfl,.inr (.inr (.inl ⟨_,v,rfl,rfl,h.move hv⟩))⟩))⟩
  | add _ _ ih jh =>
    exact binary 0 ih jh (fun _ _ _ _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl h)))⟩))
  | mul _ _ ih jh =>
    exact binary 0 ih jh (fun _ _ _ _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩))
  | pow _ _ ih jh =>
    exact binary 0 ih jh (fun _ _ _ _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr h))))⟩))

theorem formula (b : M) (p : Bd n) (depth : Nat) (hn : n = 1 + depth) :
    Builds (pair b (num 0)) 2 p.code depth := by
  induction p generalizing depth with
  | bot =>
    unfold Builds
    rw [Bd.code, node_code]
    exact ⟨_,emit (empty _) (fun _ _ => .inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩))⟩
  | eq t u =>
    exact binary 0 (term b t depth hn) (term b u depth hn)
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inl h)⟩))
  | lt t u =>
    exact binary 0 (term b t depth hn) (term b u depth hn)
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inr (.inl h))⟩))
  | imp _ _ ih jh =>
    exact binary 0 (ih depth hn) (jh depth hn)
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl h)))⟩))
  | conj _ _ ih jh =>
    exact binary 0 (ih depth hn) (jh depth hn)
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩))
  | all t _ ih =>
    exact binary 1 (term b t depth hn) (ih (depth+1) (by omega))
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl h)))))⟩))
  | ex t _ ih =>
    exact binary 1 (term b t depth hn) (ih (depth+1) (by omega))
      (fun _ _ _ _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr h)))))⟩))

theorem model_graph (p : Block 1) (k : M) :
    ∃ q : M, ∀ e : Fin 3 → M,
      e 0 = num p.code → e 1 = pair k (num 0) → e 2 = q →
      fm e (substG (.var 0) (.var 1) (.var 2)) := by
  obtain ⟨y,s,hs,hy⟩ := formula k p.body p.arity rfl
  refine ⟨pair (num p.arity) y, ?_⟩
  intro e hb ha hq
  simp only [substG, fm_ex, fm_conj, fm_eq, fm_bd, fm_cert, bv_drop, tv_zero,
    tv_wk, tv_var, tv_pair, hb, ha, hq]
  refine ⟨num 1, ?_, formBlock _ _ _ p ?_ rfl,
    num p.arity, num p.body.code, y, ?_, rfl, s, hs s (fun _ h => h), hy⟩
  · rw [numeral 0]
    exact drops_next k (drops_start _)
  · rw [tv_wk, tv_var, hb]
  · exact num_pair _ _

open A.Outer

theorem singleton (p : Block 1) :
    Laver.Arith.PA (.all (.ex (instanceGraph (.num p.code) (single (.var 1)) (.var 0)))) := by
  apply completeness
  intro M _ _
  rw [sat]
  intro k
  rw [sat_ex]
  obtain ⟨q,hq⟩ := model_graph p k
  refine ⟨q,?_⟩
  rw [instanceGraph, tri, sat_sub]
  apply hq <;> rfl

end Instance

theorem substituteFixed : SubstituteFixed := Instance.singleton A.sigmaBlock

end LTF.I
