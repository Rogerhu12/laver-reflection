import LTF.TOP3.FixedGame
import LTF.H6.Omega

/-! T3-R. Bounded counterexamples at the bottom. A bottom object
either contains all numerals or every member has a smaller label.
In particular testing just the allowed labels suffices to recognize
the row of a given finite ordinal or a given pair of objects. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B (Fm)
open LTF.H6.Names (ord mem)
variable {M : Type} [Ops M] [IsPA M] {θ : Env M} {b k i j : M} {x y z : Base M}

abbrev beta (k : M) : Base M := Omega.numeral (num 0) k

theorem betaVal (k : M) : (beta k).val = S (mul (num 2) k) := by
  change ord (num 0) k = _
  rw [Names.numeral_label,pair,pow_zero,one_mul]

theorem betaInc : lt i j → lt (beta i).val (beta j).val := by
  rw [betaVal,betaVal]
  exact fun t => succ_lt_succ (mul_lt_mul_of_pos_left t zero_lt_two)

theorem betaStep (k : M) : (beta (S k)).val = S (S (beta k).val) := by
  rw [betaVal,betaVal,mul_succ,numeral 1,numeral 0,add_succ,add_succ,add_zero]

theorem betaMem : rel (beta i) (beta j) ↔ lt i j := by
  change mem (ord (num 0) i) (ord (num 0) j) ↔ _
  exact ⟨fun h => ((Names.comparable.mp h).resolve_left (lt_irrefl _)).2,
    fun h => Names.comparable.mpr (.inr ⟨rfl,h⟩)⟩

theorem finiteMem (h : rel x (beta k)) : lt x.val (beta k).val := by
  obtain ⟨l,m,e,d⟩ := Names.mem_ord.mp h
  rcases d with bad|⟨rfl,h'⟩
  · exact (not_lt_zero _ bad).elim
  rw [e]
  exact betaInc h'

theorem bottom (x : Base M) :
    (∀ z, rel z x → lt z.val x.val) ∨ ∀ i, rel (beta i) x := by
  rcases Names.inspect x.property with ⟨i,k,e,_⟩|⟨j,_,h⟩|⟨s,e,_⟩|⟨j,_,h⟩
  · rcases zero_le i with h|h
    · right
      intro t
      change mem (ord (num 0) t) x.val
      rw [e]
      exact Names.comparable.mpr (.inl h)
    · rw [← h] at e
      have r : x = beta k := Subtype.ext e
      subst x
      exact .inl (fun _ m => finiteMem m)
  · exact (not_lt_zero _ h).elim
  · left
    intro z hz
    change mem z.val x.val at hz
    rw [e] at hz ⊢
    have sm := Names.bit_lt (Names.mem_bag.mp hz)
    have u := lt_succ.mpr (le_mul_of_pos_left zero_lt_two s)
    exact lt_trans sm (lt_trans u (fst_lt_pair ..))
  · exact (not_lt_zero _ h).elim

theorem objExt (h : ∀ z, rel z x ↔ rel z y) : x = y := by
  apply Subtype.ext
  apply Names.extensional x.property y.property
  intro u
  exact ⟨fun p => (h ⟨u,Names.initial x.property p⟩).mp p,
    fun p => (h ⟨u,Names.initial y.property p⟩).mpr p⟩

theorem Allowed.ofSlot {l : Nat} (h : le x.val (θ l).val) : Allowed b θ x :=
  .inr ⟨l,le_trans h (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))⟩

theorem slot (b : M) (θ : Env M) (l : Nat) : Allowed b θ (θ l) :=
  Allowed.ofSlot (l := l) (le_refl _)

theorem Allowed.member (a : Allowed b θ x) (h : lt y.val x.val) : Allowed b θ y := by
  rcases a with g|⟨l,g⟩
  · exact .inl (le_of_lt (lt_of_lt_of_le h g))
  · exact .inr ⟨l,le_of_lt (lt_of_lt_of_le h g)⟩

theorem checkRow {R : Base M → Prop}
    (ay : Allowed b θ y) (right : ∀ z, R z → Allowed b θ z)
    (absent : ∃ i, Allowed b θ (beta i) ∧ ¬ R (beta i))
    (agree : ∀ z, Allowed b θ z → (rel z y ↔ R z)) :
    ∀ z, rel z y ↔ R z := by
  rcases bottom y with small|all
  · exact fun z => ⟨fun h => (agree z (ay.member (small z h))).mp h,
      fun h => (agree z (right z h)).mpr h⟩
  · obtain ⟨i,hit,no⟩ := absent
    exact (no ((agree _ hit).mp (all i))).elim

theorem checkSucc {l : Nat} (h : θ l = beta k) (ay : Allowed b θ y)
    (agree : ∀ z, Allowed b θ z → (rel z y ↔ rel z (θ l) ∨ z = θ l)) :
    ∀ z, rel z y ↔ rel z (θ l) ∨ z = θ l := by
  apply checkRow ay _ _ agree
  · intro z hz
    rw [h] at hz
    rcases hz with g|rfl
    · exact Allowed.ofSlot (l := l) (by rw [h]; exact le_of_lt (finiteMem g))
    · exact Allowed.ofSlot (l := l) (by rw [h]; exact le_refl _)
  · refine ⟨S k,.inr ⟨l,?_⟩,?_⟩
    · rw [h,betaStep]
      exact le_refl _
    · rw [h]
      exact fun g => lt_irrefl _ (betaMem.mp ((Omega.step (num 0) k _).mpr g))

theorem universal {l : Nat} {p : Fm} {P : Base M → Prop}
    (h : ∀ x, Decides b (Fm.setAt θ l x) p (P x))
    (enough : (∀ x, Allowed b θ x → P x) → ∀ x, P x) :
    Decides b θ (.all l p) (∀ x, P x) := by
  rw [Decides,Play,Play]
  refine ⟨fun a x => (h x).1 (a x),?_⟩
  intro bad
  apply Classical.byContradiction
  intro no
  apply bad
  apply enough
  intro x hx
  exact Classical.byContradiction fun notP => no ⟨x,hx,(h x).2 notP⟩

#print axioms checkSucc
end LTF.TOP3.Signs
