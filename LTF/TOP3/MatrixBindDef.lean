import LTF.TOP3.MatrixAccess

/-! The two projections share the very same lower rank and
the same switch predicate, with a guard only in the positive case. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {N : Nat} {f g a₀ b₀ t₀ : (Fin N → M) → M}

private def low (L : Series T h H l) (e : Edit P) (R B v ka x z : M) :=
  ∃ k a i, ka = pair k a ∧ Rank.no a = i ∧
    counter L e R i k (minus B v a) x z

private def high (L : Series T h H l) (e : Edit P) (K R B v ka x z : M) :=
  ∃ k a i, ka = pair k a ∧ Rank.no a = i ∧
    deny L P K R i (counter L e R i k (minus B v a)) x z

private theorem lowAt : low L e R B v (pair k a) x z ↔ bindNo L e R B v k a x z := by
  refine ⟨?_,fun t => ⟨_,_,_,rfl,rfl,t⟩⟩
  rintro ⟨m,c,_,eq,rfl,t⟩
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  exact t

private theorem highAt :
    high L e K R B v (pair k a) x z ↔ bindYes L e K R B v k a x z := by
  refine ⟨?_,fun t => ⟨_,_,_,rfl,rfl,t⟩⟩
  rintro ⟨m,c,_,eq,rfl,t⟩
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  exact t

variable (D : Access L e atom)
include D

private theorem lowDef (R B : M) : Definable₄ (low L e R B) := by
  unfold Definable₄ low counter Projected
  repeat' first
    | apply dpMinus
    | apply app₄ D.switch
    | apply app₂ Rank.noDef
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem highDef (K R B : M) : Definable₄ (high L e K R B) := by
  unfold Definable₄ high deny Denied counter Projected S
  repeat' first
    | apply dpMinus
    | apply app₄ D.switch
    | apply app₂ Rank.noDef
    | apply dpGate
    | apply D.dpReach
    | apply dp_ex
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem Access.dpBindNo (R B : M)
    (u : DT f) (m : DT g) (q : DT a₀) (h : DT b₀) (d : DT t₀) :
    DP (fun y => bindNo L e R B (f y) (g y) (a₀ y) (b₀ y) (t₀ y)) := by
  simp only [← lowAt]
  exact app₄ (lowDef D R B) u (dt_pair m q) h d

theorem Access.dpBindYes (K R B : M)
    (u : DT f) (m : DT g) (q : DT a₀) (h : DT b₀) (d : DT t₀) :
    DP (fun y => bindYes L e K R B (f y) (g y) (a₀ y) (b₀ y) (t₀ y)) := by
  simp only [← highAt]
  exact app₄ (highDef D K R B) u (dt_pair m q) h d

#print axioms Access.dpBindYes
end LTF.TOP3.Command.Age.Matrix
