import LTF.TOP3.SyntaxProfile

/-! Count a bounded definable predicate in the given model, including
nonstandard intervals. A certificate is traced from its last entry to
the preceding one. Only counted entries need predecessor data. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {P Q : M → Prop} {t n x y i : M}

def Tick (p : Prop) (x y : M) := (p ∧ y = S x) ∨ (¬p ∧ y = x)

def History (P : M → Prop) (n t : M) :=
  ∀ i, lt i n → ∀ y, le y (S i) → mark t (S i) y →
    ∃ x, le x i ∧ mark t i x ∧ Tick (P i) x y

def Tally (P : M → Prop) (n x : M) :=
  le x n ∧ ∃ t, mark t n x ∧ History P n t

namespace Tally

theorem retreat (h : Tally P (S n) y) : ∃ x, Tally P n x ∧ Tick (P n) x y := by
  obtain ⟨b,t,m,g⟩ := h
  obtain ⟨x,q,w,u⟩ := g n (lt_succ_self n) y b m
  exact ⟨x,⟨q,t,w,fun i a => g i (lt_trans a (lt_succ_self _))⟩,u⟩

theorem initial (P : M → Prop) : Tally P (num 0) (num 0) := by
  let R := fun i j : M => i = j
  have d : Definable₂ R := dp_eq (dt_var 0) (dt_var 1)
  obtain ⟨t,_,u⟩ := square d (S (num 0))
  have a := zero_lt_succ (num 0 : M)
  exact ⟨le_refl _,t,(u _ _ a a).mpr rfl,fun i h => (not_lt_zero i h).elim⟩

theorem nextTick (h : Tally P n x) (step : Tick (P n) x y) : Tally P (S n) y := by
  obtain ⟨b,t,m,g⟩ := h
  have c : le y (S n) := by
    rcases step with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Wire.succMono b
    exact le_trans b (le_of_lt (lt_succ_self _))
  let R := fun i j => (le i n ∧ mark t i j) ∨ (i = S n ∧ j = y)
  have d : Definable₂ R := by
    unfold Definable₂ R le
    repeat' first
      | apply dp_mark
      | apply dp_or
      | apply dp_and
      | apply dp_eq
      | apply dp_lt
      | apply dt_var
      | apply dt_const
  obtain ⟨v,_,save⟩ := square d (S (S n))
  have keep (i j : M) (a : le i n) (b : le j i) : mark v i j ↔ mark t i j := by
    have l := lt_trans (lt_succ.mpr a) (lt_succ_self _)
    rw [save i j l (lt_of_le_of_lt b l)]
    refine ⟨?_,fun k => .inl ⟨a,k⟩⟩
    rintro (⟨_,k⟩|⟨rfl,_⟩)
    · exact k
    exact (not_lt_of_le a (lt_succ_self _)).elim
  refine ⟨c,v,(save _ _ (lt_succ_self _) (lt_succ.mpr c)).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i l z b' w
  rcases lt_succ.mp l with a|rfl
  · obtain ⟨u,q,r,s⟩ := g i a z b' ((keep _ _ (succ_le_of_lt a) b').mp w)
    exact ⟨u,q,(keep _ _ (le_of_lt a) q).mpr r,s⟩
  have r := (save _ _ (lt_succ_self _) (lt_succ.mpr b')).mp w
  have eq : z = y := (r.resolve_left (fun p => not_lt_of_le p.1 (lt_succ_self _))).2
  exact ⟨x,b,(keep _ _ (le_refl _) b).mpr m,eq.symm ▸ step⟩

omit [IsPA M] in
theorem graphDef (p : Definable P) : Definable₂ (Tally P) := by
  unfold Definable₂ Tally History Tick le S
  repeat' first
    | apply app₁ p
    | apply dp_mark
    | apply dp_all
    | apply dp_imp
    | apply dp_ex
    | apply dp_or
    | apply dp_and
    | apply dp_not
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem total (p : Definable P) (n : M) : ∃ x, Tally P n x := by
  have d : Definable (fun i => ∃ x, Tally P i x) := by
    unfold Definable
    apply dp_ex
    exact app₂ (graphDef p) (dt_var 1) (dt_var 0)
  apply induction_on n d
  · exact ⟨_,initial P⟩
  rintro i ⟨x,h⟩
  by_cases k : P i
  · exact ⟨S x,h.nextTick (.inl ⟨k,rfl⟩)⟩
  exact ⟨x,h.nextTick (.inr ⟨k,rfl⟩)⟩

#print axioms total
#print axioms retreat
end Tally
end LTF.TOP3.Command.Syntax
