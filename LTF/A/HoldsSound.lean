import LTF.A.Table
import LTF.A.Coherent
import LTF.A.TermValue

/-! Read back the answer of a marked, fixed formula at any assignment.
The cutoff may be too small for some computations. Availability of a
parent in the constructed table implies availability of its children. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {B s u : M} {n : Nat}

theorem Accurate.read (t : Accurate B B s u) (e : Fin n → M) (p : Bd n)
    (hc : lt (num p.code) B) (ha : lt (pack e) B)
    (h : mark s (num p.code) (pack e)) : mark u (num p.code) (pack e) ↔ bv e p := by
  induction p with
  | bot =>
    rw [Bd.code,num_pair,num_pair] at hc ⊢
    rw [bv_bot]
    exact ((t.closed _ ha).1 hc).2
  | eq l r =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_eq]
    change lt (node 6 (num l.code) (num r.code)) B at hc
    obtain ⟨v,w,hv,hw,_⟩ := entry_eq.mp ((t _ _ hc hc ha).1.mp h)
    rw [← term_sound e l hv,← term_sound e r hw]
    exact ((t.atomic ha v w hv hw).1 hc).2
  | lt l r =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_lt]
    change lt (node 7 (num l.code) (num r.code)) B at hc
    obtain ⟨v,w,hv,hw,_⟩ := entry_lt.mp ((t _ _ hc hc ha).1.mp h)
    rw [← term_sound e l hv,← term_sound e r hw]
    exact ((t.atomic ha v w hv hw).2 hc).2
  | imp p q ih jh =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_imp]
    change lt (node 8 (num p.code) (num q.code)) B at hc
    obtain ⟨l,r,_⟩ := entry_imp.mp ((t _ _ hc hc ha).1.mp h)
    have g := ((t.binary ha l r).1 hc).2
    rw [ih e (lt_trans (node_left ..) hc) ha l,jh e (lt_trans (node_right ..) hc) ha r] at g
    exact g
  | conj p q ih jh =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_conj]
    change lt (node 9 (num p.code) (num q.code)) B at hc
    obtain ⟨l,r,_⟩ := entry_conj.mp ((t _ _ hc hc ha).1.mp h)
    have g := ((t.binary ha l r).2 hc).2
    rw [ih e (lt_trans (node_left ..) hc) ha l,jh e (lt_trans (node_right ..) hc) ha r] at g
    exact g
  | all b p ih =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_all]
    change lt (node 11 (num b.code) (num p.code)) B at hc
    obtain ⟨v,hv,q,_⟩ := entry_all.mp ((t _ _ hc hc ha).1.mp h)
    rw [← term_sound e b hv]
    apply ((t.binder ha v hv q).1 hc).2.trans
    apply forall_congr'
    intro i
    apply imp_congr_ctx Iff.rfl
    intro hi
    obtain ⟨hb,hm⟩ := q i (lt_succ.mpr (.inl hi))
    exact ih (ext i e) (lt_trans (node_right ..) hc) hb hm
  | ex b p ih =>
    rw [Bd.code,num_pair,num_pair] at hc h ⊢
    rw [bv_ex]
    change lt (node 12 (num b.code) (num p.code)) B at hc
    obtain ⟨v,hv,q,_⟩ := entry_ex.mp ((t _ _ hc hc ha).1.mp h)
    rw [← term_sound e b hv]
    apply ((t.binder ha v hv q).2 hc).2.trans
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    obtain ⟨hb,hm⟩ := q i (lt_succ.mpr (.inl hi))
    exact ih (ext i e) (lt_trans (node_right ..) hc) hb hm

theorem holds_sound (e : Fin n → M) (p : Bd n)
    (h : Holds (num p.code) (pack e)) : bv e p := by
  obtain ⟨B,hc,ha,accept⟩ := h
  obtain ⟨s,u,hs,hu,t⟩ := has_table B
  obtain ⟨m,r⟩ := accept s hs u hu t.closed
  exact (t.read e p hc ha m).mp r

end LTF.A.Model
