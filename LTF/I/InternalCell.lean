import LTF.A.HoldsSound
import LTF.A.HoldsComplete

/-! Coded source semantics. No restriction to numerals for the code,
the environment, the bound term or the formula in the binder. -/
namespace LTF.I.Translate.Source
open A.Model A.Model.Cutoff
variable {M : Type} [Ops M] [IsPA M] {B a c v x y u w : M}

def Evaluates (c a v : M) := ∃ B, TB B c a v

private theorem enough (x y z : M) :
    ∃ B, lt x B ∧ lt y B ∧ le z B := by
  let t := add (add x y) z
  have h : lt (add x y) (S t) := lt_succ.mpr (le_add_right _ _)
  exact ⟨S t,lt_of_le_of_lt (le_add_right _ _) h,lt_of_le_of_lt (le_add_left _ _) h,
    le_of_lt (lt_succ.mpr (le_add_left _ _))⟩

theorem leaf (st : ∀ R, TStep R a c v x (num 0) (num 0) (num 0)) :
    ∃ B, TB B c a v := by
  obtain ⟨B,hc,hv,hx⟩ := enough c v (S x)
  have hz := lt_of_lt_of_le (zero_lt_succ x) hx
  exact ⟨B,tb_step hc hv (lt_of_lt_of_le (lt_succ_self x) hx) hz hz hz (st _)⟩

theorem joinSteps (l : ∃ B, TB B x a u) (r : ∃ B, TB B y a w)
    (st : ∀ R : M → M → Prop, R x u → R y w → TStep R a c v x y u w) :
    ∃ B, TB B c a v := by
  obtain ⟨L,hl⟩ := l
  obtain ⟨R,hr⟩ := r
  obtain ⟨B,hc,hv,hm⟩ := enough c v (add L R)
  have tl := tb_mono hl (le_trans (le_add_right _ _) hm)
  have tr := tb_mono hr (le_trans (le_add_left _ _) hm)
  exact ⟨B,tb_step hc hv tl.1 tr.1 tl.2.1 tr.2.1 (st _ tl tr)⟩

/-- Availability in every sufficiently large closed table, plus
correctness in every accurate table in which the entry is known. -/
def Cell (c a : M) (P : Prop) :=
  Large (Force c a P) ∧
  ∀ B s u, Accurate B B s u → lt c B → lt a B → mark s c a → (mark u c a ↔ P)

theorem Cell.truth {P : Prop} (h : Cell c a P) : Holds c a ↔ P := by
  constructor
  · rintro ⟨B,hc,ha,accept⟩
    obtain ⟨s,u,hs,hu,t⟩ := has_table B
    obtain ⟨m,r⟩ := accept s hs u hu t.closed
    exact (h.2 B s u t hc ha m).mp r
  · intro hp
    obtain ⟨L,v⟩ := h.1
    obtain ⟨hc,ha,f⟩ := v (S L) (lt_succ_self L)
    exact ⟨S L,hc,ha,fun s _ u _ cl => ⟨(f s u cl).1,(f s u cl).2.mpr hp⟩⟩

omit [IsPA M] in
theorem Cell.changeTruth {P Q : Prop} (h : Cell c a P) (e : P ↔ Q) : Cell c a Q :=
  (propext e) ▸ h

theorem Cell.canonical {P : Prop} (h : Cell c a P) : Cell c a (Holds c a) :=
  h.changeTruth h.truth.symm

theorem bot (a : M) : Cell (node 10 (num 0) (num 0)) a False := by
  constructor
  · apply ((Large.bound _).both (Large.bound _)).map
    rintro B ⟨hc,ha⟩
    exact ⟨hc,ha,fun _ _ cl => (cl _ ha).1 hc⟩
  · exact fun _ _ _ t hc ha _ => ((t.closed _ ha).1 hc).2

theorem atomic {P : Prop} (l : Evaluates x a v) (r : Evaluates y a w)
    (st : ∀ B s u, TB B x a v → TB B y a w →
      Atomic B s u a x y → Rule B s u c a P) : Large (Force c a P) := by
  obtain ⟨L,hl⟩ := l
  obtain ⟨R,hr⟩ := r
  apply (((Large.bound c).both (Large.bound a)).both
    ((Large.bound L).both (Large.bound R))).map
  rintro B ⟨⟨hc,ha⟩,ht,hr'⟩
  have left := tb_mono hl (le_of_lt ht)
  have right := tb_mono hr (le_of_lt hr')
  exact ⟨hc,ha,fun s u cl => st B s u left right ((cl _ ha).2 _ left.1 _ right.1).1 hc⟩

theorem eqCell (l : Evaluates x a v) (r : Evaluates y a w) :
    Cell (node 6 x y) a (v = w) := by
  refine ⟨atomic l r (fun _ _ _ h g k => (k _ _ h g).1),?_⟩
  intro B s u t hc ha h
  obtain ⟨i,j,hi,hj,_⟩ := entry_eq.mp ((t _ _ hc hc ha).1.mp h)
  obtain ⟨_,hv⟩ := l
  obtain ⟨_,hw⟩ := r
  rw [← tb_unique_cross hi hv,← tb_unique_cross hj hw]
  exact ((t.atomic ha i j hi hj).1 hc).2

theorem ltCell (l : Evaluates x a v) (r : Evaluates y a w) :
    Cell (node 7 x y) a (lt v w) := by
  refine ⟨atomic l r (fun _ _ _ h g k => (k _ _ h g).2),?_⟩
  intro B s u t hc ha h
  obtain ⟨i,j,hi,hj,_⟩ := entry_lt.mp ((t _ _ hc hc ha).1.mp h)
  obtain ⟨_,hv⟩ := l
  obtain ⟨_,hw⟩ := r
  rw [← tb_unique_cross hi hv,← tb_unique_cross hj hw]
  exact ((t.atomic ha i j hi hj).2 hc).2

theorem impCell {P Q : Prop} (l : Cell x a P) (r : Cell y a Q) :
    Cell (node 8 x y) a (P → Q) := by
  constructor
  · apply Cutoff.binary l.1 r.1
    intro B s u cl f g
    have h := (cl f.1 g.1).1
    rw [f.2,g.2] at h
    exact h
  · intro B s u t hc ha h
    obtain ⟨f,g,_⟩ := entry_imp.mp ((t _ _ hc hc ha).1.mp h)
    exact ((t.binary ha f g).1 hc).2.trans (imp_congr
      (l.2 B s u t (lt_trans (node_left ..) hc) ha f)
      (r.2 B s u t (lt_trans (node_right ..) hc) ha g))

theorem conjCell {P Q : Prop} (l : Cell x a P) (r : Cell y a Q) :
    Cell (node 9 x y) a (P ∧ Q) := by
  constructor
  · apply Cutoff.binary l.1 r.1
    intro B s u cl f g
    have h := (cl f.1 g.1).2
    rw [f.2,g.2] at h
    exact h
  · intro B s u t hc ha h
    obtain ⟨f,g,_⟩ := entry_conj.mp ((t _ _ hc hc ha).1.mp h)
    exact ((t.binary ha f g).2 hc).2.trans (and_congr
      (l.2 B s u t (lt_trans (node_left ..) hc) ha f)
      (r.2 B s u t (lt_trans (node_right ..) hc) ha g))

end LTF.I.Translate.Source
