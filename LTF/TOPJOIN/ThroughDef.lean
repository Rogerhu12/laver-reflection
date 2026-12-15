import LTF.TOPJOIN.Through
import LTF.TOP3.OrbitCoordinate

/-! First-order graphs for the retained row information.  Reduce the
column of a table lookup by the zero row.  Its argument, unlike the
stored table digit, need not be below 2^s. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table val2 val2_spec val2_bound)
open LTF.E.Coded.PAQuery.Table (Tail tail_lt tail_exists tail_bound)
variable {M : Type} [Ops M] [IsPA M] {s t h u v r d j k a b c p q x y z : M}
  {T : Table s t}
open LTF.E.Coded.PAQuery (Entry dpEntry)
variable {m : Nat} {A B C : (Fin m → M) → M}

def StarAt (T : Table s t) (j x z : M) := lt j (pow (num 2) s) ∧ T.star j x = z

theorem dpStarAt (a : DT A) (b : DT B) (c : DT C) :
    DP (fun σ => StarAt T (A σ) (B σ) (C σ)) := by
  have eq (j x z : M) : StarAt T j x z ↔ lt j (pow (num 2) s) ∧
      ∃ y, T.star (num 0) x = y ∧ Entry s t j y z := by
    have e : T.star j (T.star (num 0) x) = T.star j x := by
      rw [T.ld,T.zero,T.unit (T.star_lt ..)]
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r,_,rfl,(T.star_def r (T.star_lt ..) _).mpr e⟩
    rintro ⟨r,_,rfl,h⟩
    exact ⟨r,e.symm.trans ((T.star_def r (T.star_lt ..) _).mp h)⟩
  have d : Definable₄ (fun j x z (_ : M) => StarAt T j x z) := by
    unfold Definable₄
    simp only [eq]
    apply dp_and (dp_lt (dt_var 0) (dt_const _))
    apply dp_ex
    exact dp_and (app₂ (R := fun x y => T.star (num 0) x = y)
        (T.defrow (num 0)) (dt_var 2) (dt_var 0))
      (dpEntry (dt_var 1) (dt_var 0) (dt_var 3))
  exact app₄ (R := fun j x z (_ : M) => StarAt T j x z) d a b c c

def ThroughAt (T : Table s t) (u j k : M) :=
  lt j (pow (num 2) s) ∧ lt k (pow (num 2) s) ∧ Through T u j k

theorem dpThroughAt (a : DT A) (b : DT B) (c : DT C) :
    DP (fun σ => ThroughAt T (A σ) (B σ) (C σ)) := by
  have eq (u j k : M) : ThroughAt T u j k ↔
      ∃ r, ActionAt T j u r ∧ ActionAt T k u r ∧
        ∀ x q, Tail s q r → ∃ y z w,
          StarAt T j x y ∧ StarAt T k x z ∧ StarAt T q y w ∧ StarAt T q z w := by
    constructor
    · rintro ⟨hj,hk,e⟩
      refine ⟨_,⟨hj,rfl⟩,⟨hk,e.top.symm⟩,?_⟩
      intro x q hq
      exact ⟨_,_,_,⟨hj,rfl⟩,⟨hk,rfl⟩,⟨tail_lt hq,rfl⟩,tail_lt hq,(e.proj x q hq).symm⟩
    rintro ⟨_,⟨hj,rfl⟩,⟨hk,t⟩,w⟩
    refine ⟨hj,hk,t.symm,?_⟩
    intro x q hq
    obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,_,e⟩ := w x q hq
    exact e.symm
  have d : Definable₄ (fun u j k (_ : M) => ThroughAt T u j k) := by
    unfold Definable₄
    simp only [eq]
    unfold Tail
    repeat' first
      | apply dpStarAt
      | apply dpActionAt
      | apply dp_all
      | apply dp_ex
      | apply dp_and
      | apply dp_imp
      | apply dp_eq
      | apply dt_add
      | apply dt_pow
      | apply dt_var
      | apply dt_const
  exact app₄ (R := fun u j k (_ : M) => ThroughAt T u j k) d a b c c

#print axioms dpStarAt
#print axioms dpThroughAt
end LTF.TOP3.Command
