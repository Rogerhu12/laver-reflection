import LTF.H6.Free

/-! Internally finite Boolean completions. A marked code must be a leaf.
Unmarked leaves can be assigned either polarity. Extending an initial
table leaves every earlier truth bit unchanged, even with nonstandard
bounds. -/
namespace LTF.H6.Free
open LTF.A.Model
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M] {p s n t c e u k : M}

theorem Leaf.notNeg {a : M} (l : Leaf c) : c ≠ negCode a := by
  obtain ⟨i,j,h⟩ := l
  intro eq
  rcases h with rfl|rfl|rfl
  · have bad : 0 = 2 := num_inj.mp (pair_inj eq).1
    omega
  · have bad : 1 = 2 := num_inj.mp (pair_inj eq).1
    omega
  · have bad : 4 = 2 := num_inj.mp (pair_inj eq).1
    omega

theorem Leaf.notImp {a d : M} (l : Leaf c) : c ≠ atom 3 a d := by
  obtain ⟨i,j,h⟩ := l
  intro eq
  rcases h with rfl|rfl|rfl
  · have bad : 0 = 3 := num_inj.mp (pair_inj eq).1
    omega
  · have bad : 1 = 3 := num_inj.mp (pair_inj eq).1
    omega
  · have bad : 4 = 3 := num_inj.mp (pair_inj eq).1
    omega

/-- Supply a bit at k without changing any lower bit. -/
theorem putBit (t k : M) (P : Prop) : ∃ u,
    (∀ c, lt c k → (bit t c ↔ bit u c)) ∧ (bit u k ↔ P) := by
  have flag : ∃ z : M, z = num 0 ↔ P := by
    by_cases hp : P
    · exact ⟨num 0,iff_of_true rfl hp⟩
    · exact ⟨S (num 0),iff_of_false (succ_ne_zero _) hp⟩
  obtain ⟨z,hz⟩ := flag
  let Q := fun c => (lt c k ∧ bit t c) ∨ (c = k ∧ z = num 0)
  have dp : Definable Q := by
    unfold Q bit pair S
    definable
  obtain ⟨u,_,spec⟩ := comprehension dp (S k)
  refine ⟨u,?_,?_⟩
  · intro a ha
    rw [spec a (lt_trans ha (lt_succ_self _))]
    refine ⟨fun b => .inl ⟨ha,b⟩,?_⟩
    rintro (f|⟨rfl,_⟩)
    · exact f.2
    · exact (lt_irrefl _ ha).elim
  · rw [spec k (lt_succ_self _),← hz]
    exact ⟨fun a => (a.resolve_left (fun b => lt_irrefl _ b.1)).2,fun w => .inr ⟨rfl,w⟩⟩

/-- Equations imposed on the new bit by the earlier table. -/
def Legal (p s k e t : M) (P : Prop) :=
  (∀ a, k = negCode a → (P ↔ ¬ bit t a)) ∧
  (∀ a d, k = atom 3 a d → (P ↔ (bit t a → bit t d))) ∧
  (mark p k e → P) ∧ (mark s k e → ¬ P)

theorem leafLegal {P : Prop} (l : Leaf k)
    (yes : mark p k e → P) (no : mark s k e → ¬ P) : Legal p s k e t P :=
  ⟨fun _ h => (l.notNeg h).elim,fun _ _ h => (l.notImp h).elim,yes,no⟩

theorem chooseBit
    (leaf : mark p k e ∨ mark s k e → Leaf k)
    (sep : mark p k e → ¬ mark s k e) (t : M) : ∃ P, Legal p s k e t P := by
  by_cases hn : ∃ a, k = negCode a
  · obtain ⟨a,h⟩ := hn
    refine ⟨¬ bit t a,?_,?_,?_,?_⟩
    · intro x hx
      have ax : a = x := (pair_inj (pair_inj (h.symm.trans hx)).2).1
      rw [ax]
    · intro x y hx
      have bad : 2 = 3 := num_inj.mp (pair_inj (h.symm.trans hx)).1
      omega
    · exact fun m => ((leaf (.inl m)).notNeg h).elim
    · exact fun m => ((leaf (.inr m)).notNeg h).elim
  by_cases hi : ∃ a d, k = atom 3 a d
  · obtain ⟨a,d,h⟩ := hi
    refine ⟨bit t a → bit t d,fun x eq => (hn ⟨x,eq⟩).elim,?_,?_,?_⟩
    · intro x y hx
      have g := pair_inj (pair_inj (h.symm.trans hx)).2
      rw [g.1,(pair_inj g.2).1]
    · exact fun m => ((leaf (.inl m)).notImp h).elim
    · exact fun m => ((leaf (.inr m)).notImp h).elim
  exact ⟨mark p k e,fun x eq => (hn ⟨x,eq⟩).elim,fun x y eq => (hi ⟨x,y,eq⟩).elim,
    id,fun m f => sep f m⟩

theorem advance {P : Prop} (f : Compatible p s k e t) (law : Legal p s k e t P) :
    ∃ u, Compatible p s (S k) e u ∧
      (∀ c, lt c k → (bit t c ↔ bit u c)) ∧ (bit u k ↔ P) := by
  obtain ⟨u,old,top⟩ := putBit t k P
  refine ⟨u,⟨?_,?_⟩,old,top⟩
  · intro c hc a
    rcases lt_succ.mp hc with lt | eq
    · constructor
      · intro h
        have small := Choice.negSmall a
        rw [← h] at small
        exact (old c lt).symm.trans (((f.1 c lt a).1 h).trans
          (not_congr (old _ (lt_trans small lt))))
      · intro d h
        have l := Choice.leftSmall 3 a d
        have r := Choice.rightSmall 3 a d
        rw [← h] at l r
        exact (old c lt).symm.trans (((f.1 c lt a).2 d h).trans
          (imp_congr (old _ (lt_trans l lt)) (old _ (lt_trans r lt))))
    · subst c
      constructor
      · intro h
        have l := Choice.negSmall a
        rw [← h] at l
        exact top.trans ((law.1 a h).trans (not_congr (old _ l)))
      · intro d h
        have l := Choice.leftSmall 3 a d
        have r := Choice.rightSmall 3 a d
        rw [← h] at l r
        exact top.trans ((law.2.1 a d h).trans (imp_congr (old _ l) (old _ r)))
  · intro c hc
    rcases lt_succ.mp hc with lt|eq
    · exact ⟨fun m => (old _ lt).mp ((f.2 c lt).1 m),
        fun m a => (f.2 c lt).2 m ((old _ lt).mpr a)⟩
    · subst c
      exact ⟨fun m => top.mpr (law.2.2.1 m),fun m a => law.2.2.2 m (top.mp a)⟩

/-- Only separation below the requested cutoff is needed. -/
theorem extendCut (h : Compatible p s n e t) (m : M)
    (leaf : ∀ c, mark p c e ∨ mark s c e → Leaf c)
    (sep : ∀ c, lt c m → mark p c e → ¬ mark s c e) :
    ∃ u, Compatible p s m e u ∧ ∀ c, lt c n → (bit t c ↔ bit u c) := by
  let R := fun i => le i m → ∃ u, Compatible p s i e u ∧
    ∀ c, lt c n → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold Definable R le Compatible Laws negCode atom
    repeat' first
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
  suffices g : R m from g (le_refl _)
  apply induction_on m dp
  · exact fun _ => ⟨t,h.restrict (zero_le _),fun _ _ => Iff.rfl⟩
  · intro i ih limit
    have im := lt_of_lt_of_le (lt_succ_self i) limit
    by_cases l : lt i n
    · exact ⟨t,h.restrict (succ_le_of_lt l),fun _ _ => Iff.rfl⟩
    obtain ⟨z,comp,keep⟩ := ih (.inl im)
    obtain ⟨P,ok⟩ := chooseBit (leaf i) (sep i im) z
    obtain ⟨r,g,new,_⟩ := advance comp ok
    exact ⟨r,g,fun c hc => (keep c hc).trans (new _ (lt_of_lt_of_le hc (le_of_not_lt l)))⟩

theorem completeCut (p s m e : M)
    (leaf : ∀ c, mark p c e ∨ mark s c e → Leaf c)
    (sep : ∀ c, lt c m → mark p c e → ¬ mark s c e) :
    ∃ t, Compatible p s m e t := by
  have init : Compatible p s (num 0) e (num 0) :=
    ⟨fun c h => (not_lt_zero c h).elim,fun c h => (not_lt_zero c h).elim⟩
  obtain ⟨t,h,_⟩ := extendCut init m leaf sep
  exact ⟨t,h⟩

#print axioms advance
#print axioms completeCut
end LTF.H6.Free