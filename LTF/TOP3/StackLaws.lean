import LTF.TOP3.StackNext

/-! All induction predicates for the auxiliary order use only
element variables of the PA model. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def Laws (K i : M) :=
  (∀ x, Live K i x → Walk i (num 0) x x) ∧
  (∀ x y z n m, Live K i x → Live K i y → Live K i z →
    Walk i n x y → Walk i m y z → Walk i (add n m) x z) ∧
  (∀ x y z, Live K i x → Live K i y → Live K i z →
    Push i x y → Push i y z → Push i x z) ∧
  (∀ x y n, Live K i x → Live K i y → Walk i n x y → Push i x y ∧ le n K) ∧
  (∀ x z n m, Live K i x → Live K i z → Walk i (add n m) x z →
    ∃ y, Live K i y ∧ Walk i n x y ∧ Walk i m y z)

theorem dpPush {N : Nat} {u v w : (Fin N → M) → M} (p : DT u) (q : DT v) (e : DT w) :
    DP (fun z => Push (u z) (v z) (w z)) :=
  app₄ (R := fun i x y (_ : M) => Push i x y) pushDef p q e (dt_const (num 0))

theorem lawsDef (K : M) : Definable (Laws K) := by
  unfold Definable Laws le
  repeat' first
    | apply dpPush
    | apply app₄ walkDef
    | apply app₂ (liveDef K)
    | apply dp_ex
    | apply dp_all
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_eq
    | apply dp_lt
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem lawsZero (K : M) : Laws K (num 0) := by
  simp only [Laws,liveZero,walkZero,pushZero]
  refine ⟨fun _ _ => (zero_add _).symm,?_,?_,?_,?_⟩
  · intro x y z n m _ _ _ a b
    rw [a,b,add_assoc]
  · exact fun _ _ _ _ _ _ a b => le_trans b a
  · intro x y n a _ b
    rw [b] at a ⊢
    exact ⟨le_add_left ..,le_trans (le_add_right ..) a⟩
  intro x z n m a _ b
  rw [b,add_assoc] at a
  exact ⟨_,le_trans (le_add_left ..) a,b.trans (add_assoc ..),rfl⟩

theorem stepSplit (f : Laws K i) (a : Live K i x) (b : Live K i z)
    (e : Walk i (add n m) x z) :
    ∃ y, Live K i y ∧ Walk i n x y ∧ Walk i m y z :=
  f.2.2.2.2 _ _ _ _ a b e

theorem cut (f : Laws K i) (a : Live K i x) (b : Live K i z)
    (e : Walk i m x z) (l : le n m) :
    ∃ y, Live K i y ∧ Walk i n x y := by
  rcases l with l|rfl
  · obtain ⟨u,rfl⟩ := lt_iff_add.mp l
    obtain ⟨y,v,d,_⟩ := stepSplit f a b e
    exact ⟨y,v,d⟩
  exact ⟨z,b,e⟩

theorem stepJoin (f : Laws K i) (a : Live K i x) (b : Live K i y) (c : Live K i z)
    (e : Walk i n x y) (d : Walk i m y z) : Walk i (add n m) x z :=
  f.2.1 _ _ _ _ _ a b c e d

#print axioms lawsDef
#print axioms lawsZero
end LTF.TOP3.Command.Age.Stack
