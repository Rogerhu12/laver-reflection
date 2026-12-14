import LTF.TOP3.StackBound
import LTF.TOP3.AgePrice

/-! Start at the full countdown. The first guard is three and
every subsequent guard starts at zero. -/
namespace LTF.TOP3.Command.Age.Stack
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {K a b c d g h i j k m n p q r t u v w x y z : M}

def addGuard (i x _z a : M) :=
  (i = num 0 ∧ a = pair x (num 3)) ∨
    (lt (num 0) i ∧ a = pair x (num 0))

def Blank (K : M) := Fold (fun a => a = K) addGuard

theorem blankDef (K : M) : Definable₂ (Blank K) := by
  apply foldDef
  · definable
  unfold Definable₄ addGuard pair
  definable

theorem blankFirst (K : M) : Blank K (S (num 0)) (pair K (num 3)) :=
  more.mpr ⟨K,K,base.mpr rfl,base.mpr rfl,.inl ⟨rfl,rfl⟩⟩

theorem blankNext (a : Blank K (S i) x) : Blank K (S (S i)) (pair x (num 0)) :=
  more.mpr ⟨x,x,a,a,.inr ⟨zero_lt_succ _,rfl⟩⟩

def Ready (K i n : M) :=
  ∃ x y, Blank K i x ∧ Live K i x ∧ Live K i y ∧ Walk i n x y

theorem readyDef (K : M) : Definable₂ (Ready K) := by
  unfold Definable₂ Ready
  repeat' first
    | apply app₂ (blankDef K)
    | apply app₂ (liveDef K)
    | apply app₄ walkDef
    | apply dp_and
    | apply dp_ex
    | apply dt_var

theorem first (p : le (load n) K) : Ready K (S (num 0)) n := by
  have a : Live K (num 0) K := liveZero.mpr (le_refl K)
  have b := le_trans (le_of_lt (needed n)) p
  obtain ⟨y,e⟩ := (roomBottom (⟨K,le_refl _⟩ : Counter K)).mpr b
  have r := (roomNext (n := n) (g := num 3) a).mp
    ⟨y.val,liveZero.mpr y.property,walkZero.mpr e⟩
  obtain ⟨v,d,t⟩ := r.2
  exact ⟨_,v,blankFirst K,r.1,d,t⟩

theorem later (p : Ready K (S i) (reserve n (num 0))) : Ready K (S (S i)) n := by
  obtain ⟨x,y,b,a,w,t⟩ := p
  obtain ⟨f,z,c,d⟩ := (roomNext (n := n) (g := num 0) a).mp ⟨y,w,t⟩
  exact ⟨_,z,blankNext b,f,c,d⟩

theorem exactGuard (n : M) : S (S (reserve n (num 0))) = pow (num 2) (S n) := by
  have a := clock n (num 0)
  rw [advance,zero_add,← numeral 0,one_mul] at a
  rw [reserveZero,two_pow_succ,← a,succ_add,add_succ]

#print axioms readyDef
#print axioms exactGuard
end LTF.TOP3.Command.Age.Stack
