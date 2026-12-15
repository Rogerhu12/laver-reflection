import LTF.B.FromTape.Replay

/-! After deriving the independent matrix with its chosen name bound,
add *every* binder of the source closure, including vacuous ones. -/
namespace LTF.B.FromTape
open LTF.A.Model
open WellFormed (Known)
variable {M : Type} [Ops M] {B c l p a h q : M}

theorem known_def (B c l : M) : Definable (Known B c l) := by
  have dd := H.digit_def B c
  unfold Definable Known H.Seen H.pack
  simp only [List.foldr]
  unfold pair S
  definable

theorem accepted_def : Definable₂ (Accepted (M := M)) := by
  refine ⟨[],fun {k} ρ _ => ⟨A.Outer.bin prfTE (.var (slot (k := k) (0 : Fin 2)))
    (.var (slot (k := k) (1 : Fin 2))),?_⟩⟩
  intro e
  rw [binary, val, val, join_slot, join_slot]
  rfl

theorem adds_def : Definable₂ (Adds (M := M)) := by
  have dv := valid_def (M := M)
  have dh := has_def (M := M)
  have da := accepted_def (M := M)
  unfold Definable₂ Adds Extension
  apply dp_ex
  apply dp_and
  · apply dp_and
    · exact app₁ dv (dt_var 0)
    · apply dp_and
      · exact app₂ dh (dt_var 0) (dt_var 2)
      · apply dp_all
        exact dp_imp (app₂ dh (dt_var 2) (dt_var 0))
          (app₂ dh (dt_var 1) (dt_var 0))
  · exact app₂ da (dt_var 0) (dt_var 2)

variable [IsPA M]

theorem addBinder (w : Scan.WF (Source.allS h q)) (proof : Adds p q) :
    Adds p (Source.allS h q) := by
  obtain ⟨v,⟨hv,hq,old⟩,_⟩ := proof
  obtain ⟨t,⟨ht,hh,keep⟩,pr⟩ := Scan.gen hv w hq
  exact ⟨t,⟨ht,hh,fun s hs => keep s (old s hs)⟩,pr⟩

theorem reclose (ok : Source.Checked B c l)
    (cl : H.Seen B c l 3 [a,h,q]) (wf : Known B c l q) :
    Known B c l a ∧ (Adds p a → Adds p q) := by
  let P : M → Prop := fun r => ∀ i b : M, r = H.pack 3 [a,i,b] → Known B c l b →
    Known B c l a ∧ (Adds p a → Adds p b)
  have dp : Definable P := by
    have dk := known_def B c l
    have da := adds_def (M := M)
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_eq (dt_var 2)
      exact dPair (dt_const (num 3)) (dPair (dt_const a)
        (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0)))))
    · apply dp_imp
      · exact app₁ dk (dt_var 0)
      · apply dp_and
        · exact app₁ dk (dt_const a)
        · exact dp_imp (app₂ da (dt_const p) (dt_const a))
            (app₂ da (dt_const p) (dt_var 0))
  suffices s : P (H.pack 3 [a,h,q]) from s h q rfl wf
  refine ok.induct dp ?_ cl
  intro R r row ih i b e known
  subst r
  rcases row.closure with ⟨_,rfl⟩ | ⟨j,u,_,prev,rfl⟩
  · exact ⟨known,id⟩
  · obtain ⟨ka,push⟩ := ih 3 [a,j,u] prev j u rfl (knownAll ok known)
    exact ⟨ka,fun proof => addBinder (WellFormed.transfer ok known) (push proof)⟩

end LTF.B.FromTape
