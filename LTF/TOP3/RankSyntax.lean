import LTF.TOP3.NameCert
import LTF.TOP3.HeightRow

/-! The two ranks depend only on the syntax tree. An implication
passes a polarity to the right branch and its reverse to the left
branch. Only positive quantification adds a guard. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {K a b c d e g h i j k m n p q r t u v w x y z : M}

def Higher (x y z : M) := (le x y ∧ z = y) ∨ (lt y x ∧ z = x)

theorem Higher.total (x y : M) : ∃ z, Higher x y z := by
  by_cases h : lt y x
  · exact ⟨x,.inr ⟨h,rfl⟩⟩
  exact ⟨y,.inl ⟨le_of_not_lt h,rfl⟩⟩

theorem Higher.unique (p : Higher x y a) (q : Higher x y b) : a = b := by
  rcases p with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases q with ⟨l,rfl⟩|⟨l,rfl⟩
  · rfl
  · exact (not_lt_of_le h l).elim
  · exact (not_lt_of_le l h).elim
  rfl

theorem Higher.low (h : Higher x y z) : le x z ∧ le y z := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨a,le_refl _⟩
  exact ⟨le_refl _,le_of_lt a⟩

theorem Higher.high (h : Higher x y z) (a : le x k) (b : le y k) : le z k := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact b
  exact a

def Read (t c x y : M) := mark t c (pair x y)

def Rule (t c x y : M) :=
  (∃ a, c = opposite a ∧ Read t a y x) ∨
  (∃ a b i j u v, c = arrow a b ∧ Read t a i j ∧ Read t b u v ∧
    Higher j u x ∧ Higher i v y) ∨
  (∃ i a p, c = quant i a ∧ Read t a p y ∧ x = S y) ∨
  (¬ Nonleaf c ∧ x = num 0 ∧ y = num 1)

def Sound (t : M) := ∀ c x y, Read t c x y → Rule t c x y

def Graph (c x y : M) := ∃ t, Sound t ∧ Read t c x y

theorem dpRead {N : Nat} {t c x y : (Fin N → M) → M}
    (a : DT t) (b : DT c) (p : DT x) (q : DT y) :
    DP (fun o => Read (t o) (c o) (x o) (y o)) :=
  dp_mark a b (dt_pair p q)

theorem ruleDef : Definable₄ (Rule (M := M)) := by
  unfold Definable₄ Rule Higher Nonleaf opposite arrow quant LTF.H.pack le S
  simp only [List.foldr]
  repeat' first
    | apply dpRead
    | apply dp_and
    | apply dp_or
    | apply dp_not
    | apply dp_ex
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem graphDef : Definable₄ (fun c x y (_ : M) => Graph c x y) := by
  unfold Definable₄ Graph Sound
  repeat' first
    | apply dpRead
    | apply app₄ ruleDef
    | apply dp_and
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dt_var

theorem dpGraph {N : Nat} {c x y : (Fin N → M) → M} (b : DT c) (p : DT x) (q : DT y) :
    DP (fun o => Graph (c o) (x o) (y o)) :=
  app₄ (R := fun c x y (_ : M) => Graph c x y) graphDef b p q q

#print axioms graphDef
end LTF.TOP3.Command.Age.Rank
