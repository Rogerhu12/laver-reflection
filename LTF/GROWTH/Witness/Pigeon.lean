import LTF.GROWTH.Witness.Lift
import LTF.TOP3.ExpiryTable

/-! An internal descent on possible values of names. At each stage
allow a new row, so a lower value cannot appear after the selection. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity.Expiry (Tri expressed)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l r x i k q n b u a : M} {T : Table s t}
  {L : Series T h H l} {P : Slots T h M} {F : Slots T h Y} {C D Z : M → M} {O : Tri M}

private theorem boundary {A : M → M → Prop} {U : M → Prop}
    (p : Definable₂ A) (last : ∃ n, le n x ∧ A x n) :
    ∃ i n, le i x ∧ le n x ∧ A i n ∧
      ((i = num 0 ∧ ∀ j, lt j n → ¬ U j) ∨
      ∃ k, i = S k ∧ ∀ j, lt j n → ¬ A k j) := by
  apply Classical.byContradiction
  intro fail
  let B (i : M) := le i x → ∀ n, le n x → A i n → lt i n
  have d : Definable B := by
    unfold B Definable le
    repeat' first
      | apply app₂ p
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_eq
      | apply dp_lt
      | apply dt_var
      | apply dt_const
  obtain ⟨m,z,g⟩ := last
  suffices f : B x from not_lt_of_le z (f (le_refl _) m z g)
  apply induction_on x d
  · intro e n y r
    apply Classical.byContradiction
    intro bad
    exact fail ⟨_,_,e,y,r,.inl ⟨rfl,fun j t =>
      (bad (lt_of_le_of_lt (zero_le _) t)).elim⟩⟩
  intro k ih e n y r
  apply Classical.byContradiction
  intro bad
  refine fail ⟨_,_,e,y,r,.inr ⟨k,rfl,?_⟩⟩
  intro j t v
  have m := ih (le_trans (le_of_lt (lt_succ_self _)) e) j
    (le_trans (le_of_lt t) y) v
  exact bad (lt_of_le_of_lt (succ_le_of_lt m) t)

def allowed (P : Slots T h M) (O : Tri M) (a : M) (C : M → M) (n : M) :=
  ∃ j, Row T h j ∧ lt (T.action j (C (num 2))) s ∧
    O (T.action j (C (num 0))) n (P.push j a)

theorem allowedDef (p : Env.Finite P b) (o : expressed O) (a : M)
    (R : Ramp L x) (w : lt q (pow (num 2) s)) :
    Definable₂ (fun i n => allowed P O a (R.path q i) n) := by
  have eq : (fun i n => allowed P O a (R.path q i) n) = (fun i n =>
      ∃ v u j d e f, Coord R.chain.series i q (num 0) v ∧
        Coord R.chain.series i q (num 2) u ∧ Row T h j ∧
        ActionAt T j v d ∧ ActionAt T j u e ∧ lt e s ∧ P.push j a = f ∧ O d n f) := by
    funext i n
    apply propext
    constructor
    · rintro ⟨j,c,z,y⟩
      exact ⟨_,_,j,_,_,_,⟨w,rfl⟩,⟨w,rfl⟩,c,⟨c.small,rfl⟩,⟨c.small,rfl⟩,z,rfl,y⟩
    rintro ⟨_,_,j,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,c,⟨_,rfl⟩,⟨_,rfl⟩,z,rfl,y⟩
    exact ⟨j,c,z,y⟩
  rw [eq]
  unfold Definable₂
  repeat' first
    | apply app₄ (coordDef R.chain)
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply o.dp
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem pickEdge (p : Env.Finite P b) (o : expressed O) (a : M)
    (R : Ramp L x) (v : Pinned L F) (e : Edge T h H C v.point.col) :
    (∃ D, Edge T (num 0) R.r C D ∧ ∀ n, le n x → ¬ allowed P O a D n) ∨
    ∃ D Z n, (C = D ∨ Edge T (num 0) R.r C D) ∧
      Edge T (num 0) R.r D Z ∧ le n x ∧ allowed P O a Z n ∧
      ∀ j, lt j n → ¬ allowed P O a D j := by
  obtain ⟨q,b,first,step⟩ := R.ladder v e
  have head (i : M) (z : le i x) : Edge T (num 0) R.r C (R.path q i) := by
    rcases zero_le i with g|g
    · exact first.trans (step _ _ g z)
    rw [← g]
    exact first
  by_cases hit : ∃ n, le n x ∧ allowed P O a (R.path q x) n
  · right
    obtain ⟨i,n,z,y,w,t⟩ := boundary (U := allowed P O a C) (allowedDef p o a R b) hit
    rcases t with ⟨rfl,t⟩|⟨k,rfl,t⟩
    · exact ⟨_,_,n,.inl rfl,first,y,w,t⟩
    have gap := lt_succ_self k
    exact ⟨_,_,n,.inr (head k (le_trans (le_of_lt gap) z)),step _ _ gap z,y,w,t⟩
  exact .inl ⟨_,head x (le_refl _),fun n z w => hit ⟨n,z,w⟩⟩

#print axioms pickEdge
end LTF.GROWTH.Witness
