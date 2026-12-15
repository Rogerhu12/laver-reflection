import LTF.RULES.LiveExtract

/-! Two persistent supports admit Boolean completions agreeing on a
chosen definable family. This reuses the internal prefix construction
of DistPaired with leaf separation supplied directly by Live. All
cutoffs and formula codes may be nonstandard. -/
namespace LTF.RULES.LivePaired
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode Choices)
open LTF.H6.Free
open LTF.RULES.Stable (Live)

variable {M : Type} [Ops M] [IsPA M]
variable {D F : M → Prop} {W : Choices M}
variable {b p s u v e f i t w : M}

private theorem choose
    (left : Live D W p s) (right : Live D W u v)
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
      · exact left.separate yes no
      · exact crossRight joint.1 joint.2 yes no)
    have r : Legal u v i f w P := leafLegal joint.2 Or.inr (by
      intro no hit
      rcases hit with yes | yes
      · exact crossLeft joint.1 joint.2 yes no
      · exact right.separate yes no)
    exact ⟨P,P,l,r,fun _ => Iff.rfl⟩
  obtain ⟨P,l⟩ := chooseBit (fun h => left.leaf h) (fun yes no => left.separate yes no) t
  obtain ⟨Q,r⟩ := chooseBit (fun h => right.leaf h) (fun yes no => right.separate yes no) w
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
    (left : Live D W p s) (right : Live D W u v)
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

/-- Global sign agreement can be used directly because a marked leaf
in a persistent support already has its global sign. -/
theorem completeSigns (defined : Definable F) (k : M)
    (left : Live D W p s) (right : Live D W u v)
    (shape : ∀ c, F c → Leaf c ∨ (∃ a, c = negCode a) ∨ ∃ a d, c = atom 3 a d)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a d, F (atom 3 a d) → F a ∧ F d)
    (crossLeft : ∀ c, lt c k → F c → Leaf c →
      Positive D W c e → Negative D W c f → False)
    (crossRight : ∀ c, lt c k → F c → Leaf c →
      Positive D W c f → Negative D W c e → False) :
    ∃ t w, Compatible p s k e t ∧ Compatible u v k f w ∧
      ∀ c, lt c k → F c → (bit t c ↔ bit w c) :=
  complete defined k left right shape underNeg underImp
    (fun c small fresh leaf yes no => crossLeft c small fresh leaf
      (left.positive (byPositive yes)) (right.negative (byNegative no)))
    (fun c small fresh leaf yes no => crossRight c small fresh leaf
      (right.positive (byPositive yes)) (left.negative (byNegative no)))

/-- The Boolean part of an internal-code induction needs sign
agreement only at its smaller leaves. Fixed persistent supports
remove the need for a separate uniform source-challenge argument. -/
theorem booleanCase {selector : Laver.Arith.Form 4} {h c : M}
    (defined : Definable F)
    (shape : ∀ d, F d → Leaf d ∨ (∃ a, d = negCode a) ∨ ∃ a b, d = atom 3 a b)
    (underNeg : ∀ a, F (negCode a) → F a)
    (underImp : ∀ a b, F (atom 3 a b) → F a ∧ F b)
    (fresh : F c) (nonleaf : ¬ Leaf c)
    (crossLeft : ∀ d, lt d c → F d → Leaf d →
      Positive (Tower.names h) (Choice.chart selector) d e →
      Negative (Tower.names h) (Choice.chart selector) d f → False)
    (crossRight : ∀ d, lt d c → F d → Leaf d →
      Positive (Tower.names h) (Choice.chart selector) d f →
      Negative (Tower.names h) (Choice.chart selector) d e → False)
    (yes : Positive (Tower.names h) (Choice.chart selector) c e)
    (no : Negative (Tower.names h) (Choice.chart selector) c f) : False := by
  have smaller (d : M) (small : lt d (S c)) (leaf : Leaf d) : lt d c := by
    rcases lt_succ.mp small with low | eq
    · exact low
    · exact (nonleaf (eq ▸ leaf)).elim
  obtain ⟨p,s,left,fp⟩ := Stable.positiveIff.mp yes
  obtain ⟨u,v,right,fn⟩ := Stable.negativeIff.mp no
  obtain ⟨t,w,ct,cw,agree⟩ := completeSigns defined (S c) left right
    shape underNeg underImp
    (fun d small fd leaf => crossLeft d (smaller d small leaf) fd leaf)
    (fun d small fd leaf => crossRight d (smaller d small leaf) fd leaf)
  exact (fn w cw).mp ((agree c (lt_succ_self _) fresh).mp ((fp t ct).mpr trivial))

#print axioms complete
#print axioms completeSigns
#print axioms booleanCase
end LTF.RULES.LivePaired
