import LTF.Transfer.Language.Syntax
import LTF.Transfer.Language.Translate

/-! Induction on the position within an internal tape. In the term
case the induction invariant supplies a result at every fresh slot,
including the two distinct slots needed by a binary constructor. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {r h p : M}

theorem tapeInduction {R : (M → Prop) → M → Prop} {C : M → Prop}
    (d : Definable C)
    (step : ∀ (P : M → Prop) z, R P z → (∀ x, P x → C x) → C z)
    (t : Sequence.Prov R r) : C r := by
  obtain ⟨B,l,c,⟨_,_,rows⟩,j,k,_,last⟩ := t
  let T := fun i => lt i l → ∀ x, H.Digit B c i x → C x
  have dt : Definable T := by
    unfold T Definable
    apply dp_imp (dp_lt (dt_var 0) (dt_const l))
    apply dp_all
    exact dp_imp (app₂ (H.digit_def B c) (dt_var 1) (dt_var 0)) (app₁ d (dt_var 0))
  suffices T j from this k r last
  apply strong_induction_on j dt
  intro i prev il x rd
  obtain ⟨y,u,a⟩ := rows i il
  rw [H.digit_unique rd u]
  apply step _ _ a
  rintro z ⟨j,m,w⟩
  exact prev _ m (lt_trans m il) _ w

def Realized (r : M) :=
  (∀ h t, r = H.pack 0 [h,t] → Term t h) ∧
  (∀ h p, r = H.pack 1 [h,p] → Formula p h)

theorem realizedDef : Definable (Realized (M := M)) := by
  unfold Definable Realized
  apply dp_and <;> apply dp_all <;> apply dp_all <;> apply dp_imp
  · exact dp_eq (dt_var 2) (dt_pair (dt_const (num 0))
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))
  · exact app₂ termDef (dt_var 0) (dt_var 1)
  · exact dp_eq (dt_var 2) (dt_pair (dt_const (num 1))
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))
  exact app₂ formulaDef (dt_var 0) (dt_var 1)

theorem termStep {P : M → Prop} (s : TermInput P h p) (ih : ∀ z, P z → Realized z) :
    Term p h := by
  have T (u : M) (v : values P 0 [h,u]) := (ih _ v).1 h u rfl
  rcases s with ⟨i,rfl,a⟩|rfl|⟨u,rfl,b⟩|⟨u,v,b,c,rfl|rfl|rfl⟩
  · exact variableTerm a
  · exact zeroTerm _
  · exact nextTerm (T _ b)
  · exact rules.add _ _ _ (T _ b) (T _ c)
  · exact rules.mul _ _ _ (T _ b) (T _ c)
  exact rules.pow _ _ _ (T _ b) (T _ c)

theorem formStep {P : M → Prop} (s : FormInput P h p) (ih : ∀ z, P z → Realized z) :
    Formula p h := by
  have T (u : M) (v : values P 0 [h,u]) := (ih _ v).1 h u rfl
  have F (d u : M) (v : values P 1 [d,u]) := (ih _ v).2 d u rfl
  rcases s with rfl|⟨u,v,t⟩|⟨u,b,rfl|rfl⟩
  · exact bottom _
  · rcases t with ⟨b,c,rfl|rfl⟩|⟨b,c,rfl|rfl⟩|⟨b,c,rfl|rfl⟩
    · exact rules.eq _ _ _ (T _ b) (T _ c)
    · exact rules.ltF _ _ _ (T _ b) (T _ c)
    · exact rules.imp _ _ _ (F _ _ b) (F _ _ c)
    · exact rules.conj _ _ _ (F _ _ b) (F _ _ c)
    · exact rules.all _ _ _ (T _ b) (F _ _ c)
    exact rules.ex _ _ _ (T _ b) (F _ _ c)
  · exact unbounded (F _ _ b) (.inl rfl)
  exact unbounded (F _ _ b) (.inr rfl)

private theorem rowEq {k l : Nat} {h t i u : M} (e : H.pack k [h,t] = H.pack l [i,u]) :
    k = l ∧ h = i ∧ t = u :=
  ⟨num_inj.mp (pair_inj e).1,(pair_inj (pair_inj e).2).1,
    (pair_inj (pair_inj (pair_inj e).2).2).1⟩

theorem realized (t : Sequence.Prov Input r) : Realized r := by
  refine tapeInduction realizedDef ?_ t
  rintro P z (⟨i,u,rfl,s⟩|⟨i,u,rfl,s⟩) ih
  · constructor
    · intro h x e
      obtain ⟨_,rfl,rfl⟩ := rowEq e
      exact termStep s ih
    intro h x e
    exact ((by decide : (0 : Nat) ≠ 1) (rowEq e).1).elim
  constructor
  · intro h x e
    exact ((by decide : (1 : Nat) ≠ 0) (rowEq e).1).elim
  intro h x e
  obtain ⟨_,rfl,rfl⟩ := rowEq e
  exact formStep s ih

theorem WellTerm.translate (w : WellTerm p h) : Term p h := (realized w).1 _ _ rfl

theorem WellForm.translate (w : WellForm p h) : Formula p h := (realized w).2 _ _ rfl

#print axioms WellForm.translate
end LTF.B.FromTape.Translate.Language
