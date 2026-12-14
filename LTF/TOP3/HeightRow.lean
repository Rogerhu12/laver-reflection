import LTF.TOP3.WireCost
import LTF.LA2.Checker
import LTF.A.DefTerm
import LTF.A.Comprehension

/-! An arithmetic size independent of the chosen names. Every unary
or binary connective pays for its own rejection and, where necessary,
the rejection of its immediate argument. -/
namespace LTF.TOP3.Command.Height
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Wire (succMono plusMono)
variable {M : Type} [Ops M] [IsPA M] {a b c i j x y z n t v : M}

def Nonleaf (c : M) :=
  (∃ a, c = opposite a) ∨ (∃ a b, c = arrow a b) ∨ (∃ i a, c = quant i a)

def Read (t c y : M) := le y (S c) ∧ mark t c y

def Row (t c y : M) :=
  (∃ a x, c = opposite a ∧ Read t a x ∧ y = S x) ∨
  (∃ a b x z, c = arrow a b ∧ Read t a x ∧ Read t b z ∧ y = S (S (add x z))) ∨
  (∃ i a x, c = quant i a ∧ Read t a x ∧ y = S (S x)) ∨
  (¬ Nonleaf c ∧ y = num 1)

def Good (t n : M) :=
  ∀ c, lt c n → (∃ y, Read t c y) ∧ ∀ y, Read t c y → Row t c y

theorem negSmall (a : M) : lt a (opposite a) :=
  lt_trans (fst_lt_pair ..) (snd_lt_pair ..)

theorem left (a b : M) : lt a (arrow a b) :=
  lt_trans (fst_lt_pair ..) (snd_lt_pair ..)

theorem right (a b : M) : lt b (arrow a b) :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)

theorem sub (i a : M) : lt a (quant i a) :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)

theorem negRow (h : Row t (opposite a) y) : ∃ x, Read t a x ∧ y = S x := by
  rcases h with ⟨b,x,e,p,k⟩|⟨b,c,x,z,e,_⟩|⟨i,b,x,e,_⟩|⟨no,_⟩
  · have d : a = b := (pair_inj (pair_inj e).2).1
    subst b
    exact ⟨x,p,k⟩
  · exact ((show (2 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact ((show (2 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact (no (.inl ⟨a,rfl⟩)).elim

theorem impRow (h : Row t (arrow a b) y) :
    ∃ x z, Read t a x ∧ Read t b z ∧ y = S (S (add x z)) := by
  rcases h with ⟨c,x,e,_⟩|⟨c,i,x,z,e,p,q,k⟩|⟨i,c,x,e,_⟩|⟨no,_⟩
  · exact ((show (3 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj e).1)).elim
  · have ea : a = c := (pair_inj (pair_inj e).2).1
    have eb : b = i := (pair_inj (pair_inj (pair_inj e).2).2).1
    subst c
    subst i
    exact ⟨x,z,p,q,k⟩
  · exact ((show (3 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact (no (.inr (.inl ⟨a,b,rfl⟩))).elim

theorem allRow (h : Row t (quant i a) y) : ∃ x, Read t a x ∧ y = S (S x) := by
  rcases h with ⟨c,x,e,_⟩|⟨c,b,x,z,e,_⟩|⟨j,c,x,e,p,k⟩|⟨no,_⟩
  · exact ((show (4 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact ((show (4 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj e).1)).elim
  · have d : a = c := (pair_inj (pair_inj (pair_inj e).2).2).1
    subst c
    exact ⟨x,p,k⟩
  · exact (no (.inr (.inr ⟨i,a,rfl⟩))).elim

theorem leafRow (h : Row t c y) (g : ¬ Nonleaf c) : y = num 1 := by
  rcases h with ⟨a,x,e,_⟩|⟨a,b,x,z,e,_⟩|⟨i,a,x,e,_⟩|p
  · exact (g (.inl ⟨a,e⟩)).elim
  · exact (g (.inr (.inl ⟨a,b,e⟩))).elim
  · exact (g (.inr (.inr ⟨i,a,e⟩))).elim
  · exact p.2

theorem pairSum (a b : M) : le (S (add a b)) (pair a b) := by
  have l : le (S (add a b)) (mul (S a) (S b)) := by
    rw [succ_mul,mul_succ,add_succ,add_assoc]
    exact succMono (le_add_left _ _)
  exact le_trans l (le_trans (mul_le_mul_right (succ_le_of_lt (lt_two_pow_self _)) _)
    (mul_le_mul_left (succMono (le_mul_of_pos_left zero_lt_two b)) _))

theorem impBound (p : le x (S a)) (q : le z (S b)) :
    le (S (S (add x z))) (S (arrow a b)) := by
  have f : le (S (S (add a b))) (pair a (pair b (num 0))) := by
    have l := succMono (add_le_add_left (succ_le_of_lt (fst_lt_pair b (num 0))) a)
    rw [add_succ] at l
    exact le_trans l (pairSum ..)
  have r := plusMono p q
  rw [add_succ,succ_add] at r
  exact succMono (le_trans (succMono (le_trans r f)) (succ_le_of_lt (snd_lt_pair ..)))

theorem allBound (i : M) (p : le x (S a)) : le (S (S x)) (S (quant i a)) := by
  have h : lt (pair a (num 0)) (quant i a) := lt_trans (snd_lt_pair ..) (snd_lt_pair ..)
  exact succMono (le_trans (succMono (le_trans p (succ_le_of_lt (fst_lt_pair ..))))
    (succ_le_of_lt h))

theorem existsRow (g : Good t c) : ∃ y, le y (S c) ∧ Row t c y := by
  by_cases n : Nonleaf c
  · rcases n with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · obtain ⟨x,h⟩ := (g a (negSmall a)).1
      exact ⟨S x,succMono (le_trans h.1 (succ_le_of_lt (negSmall a))),.inl ⟨a,x,rfl,h,rfl⟩⟩
    · obtain ⟨x,h⟩ := (g a (left a b)).1
      obtain ⟨z,k⟩ := (g b (right a b)).1
      exact ⟨_,impBound h.1 k.1,.inr (.inl ⟨a,b,x,z,rfl,h,k,rfl⟩)⟩
    · obtain ⟨x,h⟩ := (g a (sub i a)).1
      exact ⟨_,allBound i h.1,.inr (.inr (.inl ⟨i,a,x,rfl,h,rfl⟩))⟩
  exact ⟨num 1,by rw [numeral 0]; exact succMono (zero_le _),.inr (.inr (.inr ⟨n,rfl⟩))⟩

#print axioms impBound
#print axioms existsRow
end LTF.TOP3.Command.Height
