import LTF.CHOICE.Scope
import LTF.CHOICE.TapeDomain

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})

theorem listed (n e : M) : ∃ s, D.Lists A x₀ n e s := by
  have d : Definable (fun i => ∃ s, D.Lists A x₀ i e s) := by
    simp only [Definable,D.exRead]
    apply dp_ex
    exact app₃ (D.listsDef A x₀) (dt_var 1) (dt_const e) (dt_var 0)
  apply induction_on n d
  · obtain ⟨z,h⟩ := D.empty
    exact ⟨z,⟨fun _ g => (h _ g).elim,fun _ g => (D.zeroLabel _ g).elim,
      fun _ _ ⟨_,g,_⟩ => (h _ g).elim⟩,fun _ l => (not_lt_zero _ l).elim⟩
  rintro i ⟨s,m,l⟩
  let y := ((D.names A x₀).value e i).val
  let R := fun a b => Reads r s a b ∨ (a = D.label i ∧ b = y)
  have dR : Collapse.Formula r R := by
    intro Γ instScope a b ha hb
    exact .either (TypedPure.reads (.param s) ha hb)
      (.both (.eq ha (.param _)) (.eq hb (.param _)))
  have all : ∀ a, r a (D.label (S i)) → ∃ b, r b A ∧ R a b := by
    intro a h
    rcases (D.nextLabel i _).mp h with old | rfl
    · obtain ⟨b,m',_⟩ := m.2.1 _ old
      exact ⟨b,m.2.2 _ _ m',.inl m'⟩
    exact ⟨y,((D.names A x₀).value e i).property,.inr ⟨rfl,rfl⟩⟩
  have single : ∀ a, r a (D.label (S i)) → ∀ b c, r b A → r c A → R a b → R a c → b = c := by
    rintro a _ b c _ _ g h
    rcases g with g|⟨e,g⟩ <;> rcases h with h|⟨f,h⟩
    · exact Collapse.single m g h
    · subst a
      exact (D.base.toSets.irrefl _ (Collapse.inDomain m g)).elim
    · subst a
      exact (D.base.toSets.irrefl _ (Collapse.inDomain m h)).elim
    exact g.trans h.symm
  obtain ⟨t,b,f⟩ := D.base.toSets.collect dR all single
  refine ⟨t,b,?_⟩
  intro j hj
  apply (f _ _).mpr
  refine ⟨D.below hj,((D.names A x₀).value e j).property,?_⟩
  rcases lt_succ.mp hj with old | rfl
  · exact .inl (l j old)
  exact .inr ⟨rfl,rfl⟩

variable {D A x₀} {s t : X} {n i e : M}

theorem Lists.off (a : D.Lists A x₀ n e s)
    (x : {x // r x A}) (b : D.Lists A x₀ n ((D.names A x₀).put e i x) t) :
    TOP2.AgreesOff r (D.label i) s t := by
  rintro j y ⟨ne,h⟩
  obtain ⟨k,l,rfl⟩ := (D.members n j).mp (Collapse.inDomain a.1 h)
  rw [Collapse.single a.1 h (a.2 k l)]
  have u := b.2 k l
  rw [(D.names A x₀).other _ _ (fun g => ne (congrArg D.label g))] at u
  exact u

theorem Lists.update (a : D.Lists A x₀ n e s) (l : lt i n)
    (m : MapsTo r t (D.label n) A) (off : TOP2.AgreesOff r (D.label i) s t) :
    ∃ x, D.Lists A x₀ n ((D.names A x₀).put e i x) t := by
  obtain ⟨x,k,_⟩ := m.2.1 _ (D.below l)
  refine ⟨⟨x,m.2.2 _ _ k⟩,m,?_⟩
  intro j hj
  by_cases g : j = i
  · subst j
    rw [(D.names A x₀).here]
    exact k
  rw [(D.names A x₀).other _ _ g]
  exact off _ _ ⟨fun e => g (D.inject e),a.2 j hj⟩

#print axioms listed
#print axioms Lists.update
end LTF.CHOICE.TapeModel.Data
