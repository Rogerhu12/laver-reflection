import LTF.TOP3.HeightRow

/-! PA constructs a table through any internal bound. A new table
retains the older cuts of the graph, so recursive calls on either
branch do not have to share a system of external choices. -/
namespace LTF.TOP3.Command.Height
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Wire (succMono)
variable {M : Type} [Ops M] [IsPA M] {a b c i x y z n t u k : M}

omit [IsPA M] in
theorem dpRead {m : Nat} {t c y : (Fin m → M) → M} (ht : DT t) (hc : DT c) (hy : DT y) :
    DP (fun e => Read (t e) (c e) (y e)) :=
  dp_and (dp_or (dp_lt hy (dt_add hc (dt_const _))) (dp_eq hy (dt_add hc (dt_const _))))
    (dp_mark ht hc hy)

omit [IsPA M] in
private theorem rowDef : Definable₄ (fun t c y (_ : M) => Row t c y) := by
  unfold Definable₄ Row Nonleaf opposite arrow quant H.pack S
  simp only [List.foldr]
  repeat' first
    | apply dpRead
    | apply dp_or
    | apply dp_and
    | apply dp_not
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

omit [IsPA M] in
theorem goodDef : Definable₂ (Good (M := M)) := by
  unfold Definable₂ Good
  repeat' first
    | apply dpRead
    | apply app₄ rowDef (l := fun _ => (num 0 : M))
    | apply dp_and
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem Row.transfer (h : Row t c y)
    (same : ∀ a, lt a c → ∀ x, Read t a x → Read u a x) : Row u c y := by
  rcases h with ⟨a,x,rfl,p,k⟩|⟨a,b,x,z,rfl,p,q,k⟩|⟨i,a,x,rfl,p,k⟩|p
  · exact .inl ⟨a,x,rfl,same a (negSmall a) x p,k⟩
  · exact .inr (.inl ⟨a,b,x,z,rfl,same a (left a b) x p,same b (right a b) z q,k⟩)
  · exact .inr (.inr (.inl ⟨i,a,x,rfl,same a (sub i a) x p,k⟩))
  · exact .inr (.inr (.inr p))

private theorem append (g : Good t n) : ∃ u, Good u (S n) := by
  obtain ⟨y,b,r⟩ := existsRow g
  let Q := fun c x => (lt c n ∧ Read t c x) ∨ (c = n ∧ x = y)
  have defQ : Definable₂ Q := by
    unfold Definable₂ Q
    repeat' first
      | apply dpRead
      | apply dp_or
      | apply dp_and
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  obtain ⟨u,_,put⟩ := square defQ (S (S n))
  have spec (c) (h : le c n) (x) (bx : le x (S c)) : mark u c x ↔ Q c x :=
    put c x (lt_trans (lt_succ.mpr h) (lt_succ_self _))
      (lt_succ.mpr (le_trans bx (succMono h)))
  have sync (c) (hc : lt c n) (x) : Read u c x ↔ Read t c x := by
    constructor
    · intro hit
      rcases (spec c (le_of_lt hc) x hit.1).mp hit.2 with v|⟨e,_⟩
      · exact v.2
      · exact (lt_irrefl _ (e ▸ hc : lt n n)).elim
    · intro hit
      exact ⟨hit.1,(spec c (le_of_lt hc) x hit.1).mpr (.inl ⟨hc,hit⟩)⟩
  refine ⟨u,?_⟩
  intro c h
  have send (v) (hv : Row t c v) : Row u c v :=
    hv.transfer fun a ha x => (sync a (lt_of_lt_of_le ha (lt_succ.mp h)) x).mpr
  rcases lt_succ.mp h with hc|rfl
  · obtain ⟨⟨x,hx⟩,read⟩ := g c hc
    exact ⟨⟨x,(sync c hc x).mpr hx⟩,fun z p => send _ (read z ((sync c hc z).mp p))⟩
  refine ⟨⟨y,b,(spec _ (le_refl _) _ b).mpr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
  intro z p
  rcases (spec _ (le_refl _) _ p.1).mp p.2 with v|⟨_,rfl⟩
  · exact (lt_irrefl _ v.1).elim
  exact send _ r

theorem existsGood (n : M) : ∃ t, Good t n := by
  have f := goodDef (M := M)
  apply induction_on (P := fun c => ∃ t, Good t c) n (by definable)
  · exact ⟨num 0,fun _ h => (not_lt_zero _ h).elim⟩
  rintro k ⟨t,g⟩
  exact append g

private theorem twoRows (a : Row t c x) (b : Row u c y)
    (old : ∀ i, lt i c → ∀ z w, Read t i z → Read u i w → z = w) : x = y := by
  rcases a with ⟨p,z,rfl,s,rfl⟩|⟨p,q,z,w,rfl,s,r,rfl⟩|⟨i,p,z,rfl,s,rfl⟩|⟨no,rfl⟩
  · obtain ⟨w,r,rfl⟩ := negRow b
    rw [old _ (negSmall p) _ _ s r]
  · obtain ⟨k,l,h,j,rfl⟩ := impRow b
    rw [old _ (left p q) _ _ s h,old _ (right p q) _ _ r j]
  · obtain ⟨w,r,rfl⟩ := allRow b
    rw [old _ (sub i p) _ _ s r]
  exact (leafRow b no).symm

theorem agree (g : Good t n) (h : Good u k)
    (p : lt c n) (q : lt c k) (a : Read t c x) (b : Read u c y) : x = y := by
  let P := fun l => ∀ i, lt i l → lt i n → lt i k →
    ∀ z w, Read t i z → Read u i w → z = w
  have f : Definable P := by
    unfold Definable P
    repeat' first
      | apply dpRead
      | apply dp_all
      | apply dp_imp
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  have all : P (S c) := by
    apply induction_on (S c) f
    · exact fun _ hi => (not_lt_zero _ hi).elim
    intro l ih i e pi qi z w s r
    apply twoRows ((g i pi).2 z s) ((h i qi).2 w r)
    intro j hj
    exact ih _ (lt_of_lt_of_le hj (lt_succ.mp e)) (lt_trans hj pi) (lt_trans hj qi)
  exact all _ (lt_succ_self _) p q x y a b

#print axioms existsGood
#print axioms agree
end LTF.TOP3.Command.Height
