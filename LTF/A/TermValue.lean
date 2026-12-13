import LTF.A.TermUnique
import LTF.A.Pack
import LTF.A.DefTerm
import LTF.A.Eval

/-! # Cofinality and correctness of term evaluation

A closed square can be restricted to a smaller square by comprehension.
This gives monotonicity without presupposing any enumeration of a cutoff.
Term induction is used only for existence of a cutoff for each fixed term.
Assignments and the cutoffs themselves range over the whole model.
-/
namespace LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {B C a c v x y u w : M} {n : Nat}

theorem tb_mono (h : TB B c a v) (hB : le B C) : TB C c a v := by
  have hc := lt_of_lt_of_le h.1 hB
  have hv := lt_of_lt_of_le h.2.1 hB
  refine ⟨hc,hv,?_⟩
  intro s _ cl
  have d : Definable₂ (mark s) := dp_mark (dt_const s) (dt_var 0) (dt_var 1)
  obtain ⟨r,hr,mem⟩ := square d B
  apply (mem _ _ h.1 h.2.1).mp
  apply h.2.2 r hr
  intro i hi z hz l hl j hj p hp q hq e
  apply (mem _ _ hi hz).mpr
  exact cl i (lt_of_lt_of_le hi hB) z (lt_of_lt_of_le hz hB)
    l (lt_of_lt_of_le hl hB) j (lt_of_lt_of_le hj hB)
    p (lt_of_lt_of_le hp hB) q (lt_of_lt_of_le hq hB)
    (e.map (mem _ _ hl hp).mp (mem _ _ hj hq).mp)

private theorem enough (x y z : M) :
    ∃ B, lt x B ∧ lt y B ∧ le z B := by
  let t := add (add x y) z
  have h : lt (add x y) (S t) := lt_succ.mpr (le_add_right _ _)
  exact ⟨S t,lt_of_le_of_lt (le_add_right _ _) h,lt_of_le_of_lt (le_add_left _ _) h,
    le_of_lt (lt_succ.mpr (le_add_left _ _))⟩

private theorem leaf (st : ∀ R, TStep R a c v x (num 0) (num 0) (num 0)) :
    ∃ B, TB B c a v := by
  obtain ⟨B,hc,hv,hx⟩ := enough c v (S x)
  have hz := lt_of_lt_of_le (zero_lt_succ x) hx
  exact ⟨B,tb_step hc hv (lt_of_lt_of_le (lt_succ_self x) hx) hz hz hz (st _)⟩

private theorem joinSteps (l : ∃ B, TB B x a u) (r : ∃ B, TB B y a w)
    (st : ∀ R : M → M → Prop, R x u → R y w → TStep R a c v x y u w) :
    ∃ B, TB B c a v := by
  obtain ⟨L,hl⟩ := l
  obtain ⟨R,hr⟩ := r
  obtain ⟨B,hc,hv,hm⟩ := enough c v (add L R)
  have tl := tb_mono hl (le_trans (le_add_right _ _) hm)
  have tr := tb_mono hr (le_trans (le_add_left _ _) hm)
  exact ⟨B,tb_step hc hv tl.1 tr.1 tl.2.1 tr.2.1 (st _ tl tr)⟩

theorem term_complete (e : Fin n → M) (t : Tm n) :
    ∃ B, TB B (num t.code) (pack e) (tv e t) := by
  induction t with
  | var i =>
    rw [Tm.code,num_pair,num_pair,tv_var]
    exact leaf (x := num i.val) (fun _ => .inr (.inl ⟨rfl,gets_pack e i⟩))
  | zero =>
    rw [Tm.code,num_pair,num_pair,tv_zero]
    exact leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩)
  | succ t ih =>
    rw [Tm.code,num_pair,num_pair,tv_succ]
    exact joinSteps ih ih fun _ a _ => .inr (.inr ⟨a,.inl ⟨rfl,rfl⟩⟩)
  | add t r ih jh =>
    rw [Tm.code,num_pair,num_pair,tv_add]
    exact joinSteps ih jh fun _ a b => .inr (.inr ⟨a,.inr ⟨b,.inl ⟨rfl,rfl⟩⟩⟩)
  | mul t r ih jh =>
    rw [Tm.code,num_pair,num_pair,tv_mul]
    exact joinSteps ih jh fun _ a b => .inr (.inr ⟨a,.inr ⟨b,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)
  | pow t r ih jh =>
    rw [Tm.code,num_pair,num_pair,tv_pow]
    exact joinSteps ih jh fun _ a b => .inr (.inr ⟨a,.inr ⟨b,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)

theorem term_sound (e : Fin n → M) (t : Tm n)
    (h : TB B (num t.code) (pack e) v) : v = tv e t := by
  obtain ⟨_,g⟩ := term_complete e t
  exact tb_unique_cross h g

theorem term_eventually (e : Fin n → M) (t : Tm n) :
    ∃ B, ∀ C, le B C → TB C (num t.code) (pack e) (tv e t) := by
  obtain ⟨B,h⟩ := term_complete e t
  exact ⟨B,fun _ hB => tb_mono h hB⟩

theorem term_iff (e : Fin n → M) (t : Tm n) :
    (∃ B, TB B (num t.code) (pack e) v) ↔ v = tv e t := by
  constructor
  · exact fun ⟨_,h⟩ => term_sound e t h
  · rintro rfl
    exact term_complete e t

end LTF.A.Model
