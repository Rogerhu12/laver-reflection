import LTF.H6.Coherence

/-! Two Boolean completions can agree on a definable family of codes.
The hypotheses are precisely separation of the selected leaf decisions
and closure under Boolean children. No new condition is imposed on
either original compatibility relation. -/
namespace LTF.RULES.DistPaired
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode Choices)
open LTF.H6.Free

variable {M : Type} [Ops M] [IsPA M]
variable {D F : M → Prop} {W : Choices M}
variable {b p s u v e f i t w : M}

private theorem choose
    (left : Mask D W b p s) (right : Mask D W b u v)
    (shape : F i → Leaf i ∨ (∃ a, i = negCode a) ∨ ∃ a d, i = atom 3 a d)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a d, F (atom 3 a d) → F a ∧ F d)
    (crossLeft : F i → Leaf i → mark p i e → ¬ mark v i f)
    (crossRight : F i → Leaf i → mark u i f → ¬ mark s i e)
    (agree : ∀ c, lt c i → F c → (bit t c ↔ bit w c)) :
    ∃ P Q : Prop, Legal p s i e t P ∧ Legal u v i f w Q ∧ (F i → (P ↔ Q)) := by
  by_cases joint : F i ∧ Leaf i
  · let P := mark p i e ∨ mark u i f
    have l : Legal p s i e t P := leafLegal joint.2 Or.inl (by
      intro no hit
      rcases hit with yes | yes
      · exact separate left i e yes no
      · exact crossRight joint.1 joint.2 yes no)
    have r : Legal u v i f w P := leafLegal joint.2 Or.inr (by
      intro no hit
      rcases hit with yes | yes
      · exact crossLeft joint.1 joint.2 yes no
      · exact separate right i f yes no)
    exact ⟨P,P,l,r,fun _ => Iff.rfl⟩
  obtain ⟨P,l⟩ := chooseBit (fun h => left.leaf i e h) (separate left i e) t
  obtain ⟨Q,r⟩ := chooseBit (fun h => right.leaf i f h) (separate right i f) w
  refine ⟨P,Q,l,r,?_⟩
  intro fresh
  rcases shape fresh with leaf | ⟨a,eq⟩ | ⟨a,d,eq⟩
  · exact (joint ⟨fresh,leaf⟩).elim
  · subst i
    exact (l.1 a rfl).trans
      ((not_congr (agree a (Choice.negSmall a) (underNeg a fresh))).trans
        (r.1 a rfl).symm)
  · subst i
    have children := underImp a d fresh
    exact (l.2.1 a d rfl).trans
      ((imp_congr (agree a (Choice.leftSmall 3 a d) children.1)
        (agree d (Choice.rightSmall 3 a d) children.2)).trans (r.2.1 a d rfl).symm)

theorem complete (defined : Definable F) (k : M)
    (left : Mask D W b p s) (right : Mask D W b u v)
    (shape : ∀ c, F c → Leaf c ∨ (∃ a, c = negCode a) ∨ ∃ a d, c = atom 3 a d)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a d, F (atom 3 a d) → F a ∧ F d)
    (crossLeft : ∀ c, lt c k → F c → Leaf c → mark p c e → ¬ mark v c f)
    (crossRight : ∀ c, lt c k → F c → Leaf c → mark u c f → ¬ mark s c e) :
    ∃ t w, Compatible p s k e t ∧ Compatible u v k f w ∧
      ∀ c, lt c k → F c → (bit t c ↔ bit w c) := by
  let R := fun n => le n k → ∃ t w, Compatible p s n e t ∧ Compatible u v n f w ∧
    ∀ c, lt c n → F c → (bit t c ↔ bit w c)
  have dp : Definable R := by
    unfold Definable R le Compatible Laws negCode atom
    repeat' first
      | apply app₁ defined
      | apply dp_mark
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
      | apply dp_ex
  suffices done : R k from done (le_refl _)
  apply induction_on k dp
  · intro _
    have zero (p s e : M) : Compatible p s (num 0) e (num 0) :=
      ⟨fun c h => (not_lt_zero c h).elim,fun c h => (not_lt_zero c h).elim⟩
    exact ⟨num 0,num 0,zero p s e,zero u v f,fun c h => (not_lt_zero c h).elim⟩
  · intro n ih bound
    have nk : lt n k := lt_of_lt_of_le (lt_succ_self n) bound
    obtain ⟨t,w,ct,cw,agree⟩ := ih (.inl nk)
    obtain ⟨P,Q,lawP,lawQ,pq⟩ := choose left right (shape n) underNeg underImp
      (crossLeft n nk) (crossRight n nk) agree
    obtain ⟨t',ct',keepT,atT⟩ := advance ct lawP
    obtain ⟨w',cw',keepW,atW⟩ := advance cw lawQ
    refine ⟨t',w',ct',cw',?_⟩
    intro c hc fresh
    rcases lt_succ.mp hc with low | eq
    · exact (keepT c low).symm.trans ((agree c low fresh).trans (keepW c low))
    · subst c
      exact atT.trans ((pq fresh).trans atW.symm)

#print axioms complete
end LTF.RULES.DistPaired
