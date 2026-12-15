import LTF.H6.AgreementAtoms

/-! A target counterexample condition moves the changed value of a failed
instance into the image while preserving the other coordinates. This
condition remains an explicit input until proved for the common levels. -/
namespace LTF.TOP3
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Transport EachTuple SameAtoms Single single transport_at)

variable {α : Type} {r : α → α → Prop} {e n V W F S T s t i a : α}

def Compare (r : α → α → Prop) (e n V W S T a : α) :=
  ∀ s t, Maps r s n V → Maps r t n W → Transport r e n s t →
    (Entry r S a s ↔ Entry r T a t)

def Changes (r : α → α → Prop) (n V : α) :=
  ∀ s, Maps r s n V → ∀ i, r i n → ∀ x, r x V →
    ∃ u, Maps r u n V ∧ (∀ j y, j ≠ i ∧ Entry r s j y → Entry r u j y) ∧
      Entry r u i x

def Counter (r : α → α → Prop) (e n V W F T : α) :=
  ∀ s t, Maps r s n V → Maps r t n W → Transport r e n s t →
  ∀ i a, r i n → r a F →
  ∀ u, Maps r u n W → (∀ j y, j ≠ i ∧ Entry r t j y → Entry r u j y) →
    ¬ Entry r T a u →
    ∃ x y w, r x V ∧ Entry r e x y ∧ Maps r w n W ∧
      (∀ j z, j ≠ i ∧ Entry r t j z → Entry r w j z) ∧
      Entry r w i y ∧ ¬ Entry r T a w

theorem atoms (one : Single r e) (tuples : EachTuple r e n V W)
    (src : Maps r s n V) (dst : Maps r t n W) (move : Transport r e n s t) :
    SameAtoms r n s t := by
  obtain ⟨w,hw,mw,same⟩ := tuples s src
  intro i j ij
  obtain ⟨x,u,hx,hu,ex⟩ := move i ij.1
  obtain ⟨y,v,hy,hv,ey⟩ := move j ij.2
  have wu := transport_at mw (single src.1) one ij.1 hx ex
  have wv := transport_at mw (single src.1) one ij.2 hy ey
  have step (P : α → α → Prop) :
      H6.Atomic.Values r P w i j ↔ H6.Atomic.Values r P t i j :=
    (H6.Atomic.valuesAt P (single hw.1) wu wv).trans
      (H6.Atomic.valuesAt P (single dst.1) hu hv).symm
  exact ⟨(same i j ij).1.trans (step Eq), (same i j ij).2.trans (step r)⟩

theorem away {u w : α} (one : Single r e)
    (dst : Maps r t n W) (src' : Maps r u n V)
    (move : Transport r e n s t) (next : Transport r e n u w)
    (off : ∀ j y, j ≠ i ∧ Entry r s j y → Entry r u j y) :
    ∀ j y, j ≠ i ∧ Entry r t j y → Entry r w j y := by
  rintro j y ⟨ne,read⟩
  have hj : r j n := by
    obtain ⟨z,hz,p⟩ := read
    obtain ⟨k,b,hk,q⟩ := dst.1.1 z hz
    exact (G.op_unique (r := r) (p := z) (x := j) (y := y) (a := k) (b := b)
      p q).1.symm ▸ hk
  obtain ⟨x,v,hx,hv,edge⟩ := move j hj
  have ev := single dst.1 j y v read hv
  subst v
  exact transport_at next (single src'.1) one hj (off j x ⟨ne,hx⟩) edge

theorem binder (one : Single r e) (tuples : EachTuple r e n V W)
    (put : Changes r n V) (back : Counter r e n V W F T)
    (hi : r i n) (ha : r a F) (ih : Compare r e n V W S T a)
    (src : Maps r s n V) (dst : Maps r t n W) (move : Transport r e n s t) :
    (∀ u, Maps r u n V ∧ (∀ j x, j ≠ i ∧ Entry r s j x → Entry r u j x) →
      Entry r S a u) ↔
    (∀ w, Maps r w n W ∧ (∀ j y, j ≠ i ∧ Entry r t j y → Entry r w j y) →
      Entry r T a w) := by
  constructor
  · rintro allSrc u ⟨hu,ou⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,y,w,hx,edge,hw,ow,hy,no⟩ := back s t src dst move i a hi ha u hu ou bad
    obtain ⟨v,hv,ov,atx⟩ := put s src i hi x hx
    have mw : Transport r e n v w := by
      intro j hj
      by_cases eq : j = i
      · subst j
        exact ⟨x,y,atx,hy,edge⟩
      · obtain ⟨b,c,hb,hc,bc⟩ := move j hj
        exact ⟨b,c,ov j b ⟨eq,hb⟩,ow j c ⟨eq,hc⟩,bc⟩
    exact no ((ih v w hv hw mw).mp (allSrc v ⟨hv,ov⟩))
  · rintro allDst u ⟨hu,ou⟩
    obtain ⟨w,hw,mw,_⟩ := tuples u hu
    exact (ih u w hu hw mw).mpr (allDst w ⟨hw,away one dst hu move mw ou⟩)

#print axioms atoms
#print axioms away
#print axioms binder
end LTF.TOP3
