import LTF.B.FromTape.SourceRows
import LTF.B.FromTape.Defs

/-! Internal structural induction, independent of a particular trace.
The bound on closure matters: it gives the one-step inversion principle
even when the formula code is not a standard numeral. -/
namespace LTF.B.FromTape.Syntax
open LTF.A.Model HeadCheck
open Source (IsAtom equal member negS impS allS)
variable {M : Type} [Ops M] {n a b x : M}

def Shape (P : M → Prop) (n : M) :=
  (∃ x y, IsAtom n x y) ∨ (∃ a, n = negS a ∧ P a) ∨
  (∃ a b, n = impS a b ∧ P a ∧ P b) ∨ (∃ x a, n = allS x a ∧ P a)

def Formed (n : M) :=
  ∀ s, (∀ j, lt j (S n) → Shape (bit s) j → bit s j) → bit s n

theorem shape_def {P : M → Prop} (d : Definable P) : Definable (Shape P) := by
  unfold Definable Shape IsAtom equal member negS impS allS H.pack
  simp only [List.foldr]
  unfold pair S
  definable

theorem formed_def : Definable (Formed (M := M)) := by
  have db : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable Formed Shape IsAtom equal member negS impS allS H.pack
  simp only [List.foldr]
  unfold pair S
  definable

variable [IsPA M]

theorem map {P Q : M → Prop} (d : Shape P n)
    (f : ∀ j, lt j n → P j → Q j) : Shape Q n := by
  rcases d with atom | ⟨u,rfl,hu⟩ | ⟨u,v,rfl,hu,hv⟩ | ⟨i,u,rfl,hu⟩
  · exact .inl atom
  · exact .inr (.inl ⟨u,rfl,f _ (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) hu⟩)
  · exact .inr (.inr (.inl ⟨u,v,rfl,
      f _ (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) hu,
      f _ (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) hv⟩))
  · exact .inr (.inr (.inr ⟨i,u,rfl,
      f _ (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) hu⟩))

theorem introShape (d : Shape Formed n) : Formed n := by
  intro s cl
  apply cl n (lt_succ_self _)
  apply map d
  intro j hj ok
  exact ok s (fun i hi => cl i (lt_trans hi (succ_lt_succ hj)))

theorem unfolded (h : Formed n) : Shape Formed n := by
  obtain ⟨s,_,hs⟩ := comprehension (shape_def formed_def) (S n)
  apply (hs n (lt_succ_self _)).mp
  apply h s
  intro i hi shape
  apply (hs _ hi).mpr
  exact map shape (fun j hj g => introShape ((hs j (lt_trans hj hi)).mp g))

theorem zero : ¬ Formed (num 0 : M) := by
  intro h
  rcases unfolded h with ⟨x,y,e⟩|⟨_,e,_⟩|⟨_,_,e,_,_⟩|⟨_,_,e,_⟩
  · rcases e with e|e <;> exact (nonzero _ _ e.symm).elim
  all_goals exact (nonzero _ _ e.symm).elim

theorem eqF (x y : M) : Formed (equal x y) :=
  introShape (.inl ⟨x,y,.inl rfl⟩)

theorem memF (x y : M) : Formed (member x y) :=
  introShape (.inl ⟨x,y,.inr rfl⟩)

theorem neg (h : Formed a) : Formed (negS a) :=
  introShape (.inr (.inl ⟨a,rfl,h⟩))

theorem imp (h : Formed a) (k : Formed b) : Formed (impS a b) :=
  introShape (.inr (.inr (.inl ⟨a,b,rfl,h,k⟩)))

theorem all (x : M) (h : Formed a) : Formed (allS x a) :=
  introShape (.inr (.inr (.inr ⟨x,a,rfl,h⟩)))

theorem conj (h : Formed a) (k : Formed b) : Formed (Source.andS a b) := neg (imp h (neg k))
theorem equiv (h : Formed a) (k : Formed b) : Formed (Source.iffS a b) :=
  conj (imp h k) (imp k h)
theorem ex (x : M) (h : Formed a) : Formed (Source.exS x a) := neg (all x (neg h))

theorem fromTape {B c l k : M} (ok : Source.Checked B c l)
    (h : H.Seen B c l 0 [a,k]) : Formed a := by
  let P : M → Prop := fun r => ∀ p t : M, r = H.pack 0 [p,t] → Formed p
  have dp : Definable P := by
    have df := formed_def (M := M)
    unfold Definable P H.pack
    simp only [List.foldr]
    unfold pair S
    definable
  suffices e : P (H.pack 0 [a,k]) from e a k rfl
  refine ok.induct dp ?_ h
  intro R r row ih p t eq
  subst r
  rcases row.wf with ⟨i,j,atom,_,_⟩|⟨u,rfl,hu⟩|⟨u,v,rfl,hu,hv⟩|⟨i,u,rfl,_,hu⟩
  · exact introShape (.inl ⟨i,j,atom⟩)
  · exact neg (ih _ _ hu _ _ rfl)
  · exact imp (ih _ _ hu _ _ rfl) (ih _ _ hv _ _ rfl)
  · exact all _ (ih _ _ hu _ _ rfl)

end LTF.B.FromTape.Syntax
