import LTF.B.FromTape.TranslateDecode
import LTF.B.FromTape.TranslateFire
import LTF.A.DefTerm

/-! Reconstruct implementation value graphs with their own temporary
names. The invariant quantifies over all starting indices and output
names, so changing the allocation discipline under a binder is harmless. -/
namespace LTF.B.FromTape.Translate
open LTF.A.Model

variable {M : Type} [Ops M]

private def Good (r : M) : Prop :=
  (∀ h t z f, r = H.pack 0 [h,t,z,f] → Value h t) ∧
  (∀ h p f, r = H.pack 1 [h,p,f] → Matrix h p) ∧
  (∀ h b f, r = H.pack 2 [h,b,f] → Block h b)

private theorem good_def : Definable (Good (M := M)) := by
  have dw := Syntax.formed_def (M := M)
  have dd := derives_def (M := M)
  unfold Definable Good
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 4) (dPair (dt_const (num 0)) (dPair (dt_var 3) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0)))))))
    · unfold Value
      apply dp_all
      apply dp_all
      apply dp_ex
      exact dp_and
        (app₁ dw (dt_var 0))
        (app₁ dd (dPair (dt_const (num 3)) (dPair (dt_var 5) (dPair (dt_var 6) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0)))))))))
  · apply dp_and
    · apply dp_all
      apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_eq (dt_var 3) (dPair (dt_const (num 1)) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
      · unfold Matrix
        apply dp_ex
        exact dp_and
          (app₁ dw (dt_var 0))
          (app₁ dd (dPair (dt_const (num 4)) (dPair (dt_var 2) (dPair (dt_var 3) (dPair (dt_var 0) (dt_const (num 0)))))))
    · apply dp_all
      apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_eq (dt_var 3) (dPair (dt_const (num 2)) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
      · unfold Block
        apply dp_ex
        apply dp_ex
        apply dp_ex
        exact dp_and
          (dp_eq (dt_var 4) (dPair (dt_var 2) (dt_var 1)))
          (dp_and
            (app₁ dw (dt_var 0))
            (app₁ dd (dPair (dt_const (num 5)) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 5) (dPair (dt_var 0) (dt_const (num 0)))))))))

variable [IsPA M]

private theorem advance (R : H.Prior M) (r : M) (st : Step R r)
    (ih : ∀ k xs, R k xs → Good (H.pack k xs)) : Good r := by
  have tv {d a z g : M} (h : R 0 [d,a,z,g]) : Value d a :=
    (ih _ _ h).1 _ _ _ _ rfl
  have fm {d a g : M} (h : R 1 [d,a,g]) : Matrix d a :=
    (ih _ _ h).2.1 _ _ _ rfl
  refine ⟨?_,?_,?_⟩
  · rintro d t z f rfl
    rcases st.term with ⟨i,l,rfl,e,_⟩|⟨rfl,_⟩|⟨u,g,rfl,hu,_⟩|⟨u,v,g,l,hu,hv,hk⟩
    · exact varValue i l e
    · exact zeroValue d
    · exact succValue (tv hu)
    · rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
      · exact addValue (tv hu) (tv hv)
      · exact mulValue (tv hu) (tv hv)
      · exact powValue (tv hu) (tv hv)
  · rintro d p f rfl
    rcases st.matrix with ⟨rfl,_⟩|⟨u,v,g,l,hk⟩
    · exact botMatrix d
    rcases hk with ⟨hu,hv,hk⟩|⟨hu,hv,hk⟩|⟨hu,hv,hk⟩
    · rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact eqMatrix (tv hu) (tv hv)
      · exact ltMatrix (tv hu) (tv hv)
    · rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact impMatrix (fm hu) (fm hv)
      · exact conjMatrix (fm hu) (fm hv)
    · rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact allMatrix (tv hu) (fm hv)
      · exact exMatrix (tv hu) (fm hv)
  · rintro d b f rfl
    obtain ⟨k,p,rfl,hk⟩ := st.block
    rcases hk with ⟨rfl,hp⟩|⟨j,g,rfl,hp,_⟩
    · exact nilBlock (fm hp)
    · exact succBlock ((ih _ _ hp).2.2 _ _ _ rfl)

theorem matrix_exists {B c l h a f : M} (ok : Checked B c l)
    (e : H.Seen B c l 1 [h,a,f]) : Matrix h a :=
  (ok.induct good_def advance e).2.1 _ _ _ rfl

theorem block_exists {B c l h a f : M} (ok : Checked B c l)
    (e : H.Seen B c l 2 [h,a,f]) : Block h a :=
  (ok.induct good_def advance e).2.2 _ _ _ rfl

/-- The ordinary implementation branch is available for every input
accepted by the independent translation, including nonstandard tapes. -/
theorem ordinary_formed (ρ : Fin 5 → M) (h : sat ρ I.Direct.independent.translate) :
    ∃ v, Syntax.Formed v ∧ sat (ext (ρ 1) (ext v Fin.elim0)) I.Translate.ordinary := by
  obtain ⟨B,c,l,ok,root⟩ := read ρ h
  exact answer ((ok.induct good_def advance root).2.2 _ _ _ rfl)

theorem ordinary_exists (ρ : Fin 5 → M) (h : sat ρ I.Direct.independent.translate) :
    ∃ v, sat (ext (ρ 1) (ext v Fin.elim0)) I.Translate.ordinary := by
  obtain ⟨v,_,tr⟩ := ordinary_formed ρ h
  exact ⟨v,tr⟩

end LTF.B.FromTape.Translate
