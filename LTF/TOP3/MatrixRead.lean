import LTF.TOP3.MatrixTable

/-! The four clauses are disjoint as numerical codes even on a
nonstandard input whose subexpressions are not well formed. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)

variable (f : M → Prop) (p q : M → M → Prop) (result : Prop)

theorem reverseCase (a : M) : caseOf (opposite a) f p q result ↔ f a := by
  refine ⟨?_,fun r => .inl ⟨a,rfl,r⟩⟩
  rintro (⟨b,h,r⟩|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨n,_⟩)
  · rwa [show a = b from (pair_inj (pair_inj h).2).1]
  · exact ((show (2 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj h).1)).elim
  · exact ((show (2 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj h).1)).elim
  exact (n (.inl ⟨a,rfl⟩)).elim

theorem arrowCase (a b : M) : caseOf (arrow a b) f p q result ↔ p a b := by
  refine ⟨?_,fun r => .inr (.inl ⟨a,b,rfl,r⟩)⟩
  rintro (⟨_,h,_⟩|⟨u,v,h,r⟩|⟨_,_,h,_⟩|⟨n,_⟩)
  · exact ((show (3 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj h).1)).elim
  · rwa [show a = u from (pair_inj (pair_inj h).2).1,
      show b = v from (pair_inj (pair_inj (pair_inj h).2).2).1]
  · exact ((show (3 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj h).1)).elim
  exact (n (.inr (.inl ⟨a,b,rfl⟩))).elim

theorem quantCase (i a : M) : caseOf (quant i a) f p q result ↔ q i a := by
  refine ⟨?_,fun r => .inr (.inr (.inl ⟨i,a,rfl,r⟩))⟩
  rintro (⟨_,h,_⟩|⟨_,_,h,_⟩|⟨u,v,h,r⟩|⟨n,_⟩)
  · exact ((show (4 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj h).1)).elim
  · exact ((show (4 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj h).1)).elim
  · rwa [show i = u from (pair_inj (pair_inj h).2).1,
      show a = v from (pair_inj (pair_inj (pair_inj h).2).2).1]
  exact (n (.inr (.inr ⟨i,a,rfl⟩))).elim

theorem leafCase (h : ¬ Height.Nonleaf c) : caseOf c f p q result ↔ result := by
  refine ⟨?_,fun r => .inr (.inr (.inr ⟨h,r⟩))⟩
  rintro (⟨a,u,_⟩|⟨a,b,u,_⟩|⟨i,a,u,_⟩|⟨_,v⟩)
  · exact (h (.inl ⟨a,u⟩)).elim
  · exact (h (.inr (.inl ⟨a,b,u⟩))).elim
  · exact (h (.inr (.inr ⟨i,a,u⟩))).elim
  exact v

end LTF.TOP3.Command.Age.Matrix
