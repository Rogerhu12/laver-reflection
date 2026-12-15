import LTF.Transfer.Language.EraseRows

/-! Erasing the set-formula outputs of an internal arithmetic translation
gives a proof of formation using the independent syntax rules. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {h t p q r z f : M}

private theorem keepTerm (w : WellTerm t h) : Erased (H.pack 0 [h,t,z,f]) := by
  constructor
  · intro i u v g e
    have a : h = i := (pair_inj (pair_inj e).2).1
    have b : t = u := (pair_inj (pair_inj (pair_inj e).2).2).1
    rwa [← a,← b]
  intro i u g e
  exact ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1)).elim

private theorem keepForm (w : WellForm p h) : Erased (H.pack 1 [h,p,f]) := by
  constructor
  · intro i u v g e
    exact ((by decide : (1 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1)).elim
  intro i u g e
  have a : h = i := (pair_inj (pair_inj e).2).1
  have b : p = u := (pair_inj (pair_inj (pair_inj e).2).2).1
  rwa [← a,← b]

theorem erase (a : Sequence.Prov Gate r) : Erased r := by
  refine tapeInduction erasedDef ?_ a
  rintro P x (⟨i,u,v,g,rfl,_,s⟩|⟨i,u,g,rfl,s⟩|⟨i,u,g,rfl,y,k,b,d⟩) ih
  · exact keepTerm (eraseValue s ih)
  · exact keepForm (eraseMatrix s ih)
  have w := (ih _ b).2 (S i) y k rfl
  rcases d with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact keepForm (wellBinder w (.inl rfl))
  exact keepForm (wellBinder w (.inr rfl))

theorem Answer.wellForm (a : Answer h p q) : WellForm p h :=
  (erase a).2 h p q rfl

theorem formulaIff : Formula p h ↔ WellForm p h :=
  ⟨fun ⟨_,a⟩ => a.wellForm,WellForm.translate⟩

theorem termIff : Term t h ↔ WellTerm t h := by
  refine ⟨?_,WellTerm.translate⟩
  intro a
  obtain ⟨g,v⟩ := a h (lt_irrefl _)
  exact (erase v).1 h t h g rfl

#print axioms Answer.wellForm
#print axioms formulaIff
#print axioms termIff
end LTF.B.FromTape.Translate.Language
