import LTF.TOP3.RankCost

/-! The auxiliary order of height one above the peak is sufficient
even for unchecked codes strictly below the tape bound. The spare
level comes from the numerical tag of a universal formula. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Syntax (tower higher smallerNeg smallerArrow smallerAll)
variable {M : Type} [Ops M] [IsPA M] {i a c d r : M}

private def cap (r : M) := S (S (S (S (add r r))))

private def Within (c : M) :=
  ∀ x y, Graph c x y → ∀ r p q, tower (cap r) = p → tower (S (cap r)) = q →
    (lt c p → le x (S r)) ∧ (lt c q → le y (S r))

private theorem withinDef : Definable (Within (M := M)) := by
  unfold Definable Within cap le S
  repeat' first
    | apply dpGraph
    | apply app₂ (R := fun i j : M => tower i = j) Syntax.towerDef
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem smallQuant (h : lt (quant i a) (tower (cap r))) :
    ∃ u, r = S u ∧ lt a (tower (S (cap u))) := by
  rcases zero_or_succ r with rfl|⟨u,rfl⟩
  · have eq : tower (cap (num 0 : M)) = pow (num 2) (num 4) := by
      rw [cap,add_zero,Syntax.rise,Syntax.rise,Syntax.rise,Syntax.rise,Syntax.start,
        ← num_pow,← num_pow,← num_pow] <;> rfl
    rw [eq] at h
    exact (not_lt_of_le (Syntax.powPair ..) h).elim
  refine ⟨u,rfl,?_⟩
  rw [cap,succ_add,add_succ] at h
  exact smallerAll h

private theorem within (c : M) : Within c := by
  apply strong_induction_on c withinDef
  intro t ih x y g r p q ep eq
  rw [← ep,← eq]
  have sub (a : M) (h : lt a t) (i j : M) (e : Graph a i j) (u : M) :=
    ih a h i j e u _ _ rfl rfl
  by_cases h : Height.Nonleaf t
  · rcases h with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · have z := sub a (Height.negSmall _) _ _ (readFlip g) r
      exact ⟨fun f => z.2 (lt_trans (lt_trans (Height.negSmall _) f) (higher _)),
        fun f => z.1 (smallerNeg f)⟩
    · obtain ⟨i,j,m,k,l,v,f,w⟩ := readImp g
      have left := sub a (Height.left ..) _ _ l r
      have right := sub b (Height.right ..) _ _ v r
      exact ⟨fun z => f.high (left.2 (lt_trans (lt_trans (Height.left ..) z) (higher _)))
          (right.1 (lt_trans (Height.right ..) z)),
        fun z => w.high (left.1 (smallerArrow z).1) (right.2 (lt_trans (Height.right ..) z))⟩
    obtain ⟨b,k,rfl⟩ := readAll g
    constructor
    · intro z
      obtain ⟨u,rfl,small⟩ := smallQuant z
      exact Wire.succMono ((sub a (Height.sub ..) _ _ k u).2 small)
    exact fun z => (sub a (Height.sub ..) _ _ k r).2 (lt_trans (Height.sub ..) z)
  obtain ⟨rfl,rfl⟩ := readLeaf g h
  rw [numeral 0]
  exact ⟨fun _ => zero_le _,fun _ => Wire.succMono (zero_le _)⟩

theorem fits (h : lt c d) :
    le (yes c) (S (Syntax.peak d)) ∧ le (no c) (S (Syntax.peak d)) := by
  have t := within c _ _ (value c) (Syntax.peak d) _ _ rfl rfl
  have v : lt c (tower (cap (Syntax.peak d))) :=
    lt_trans h (lt_trans (Syntax.peakBound d) (higher _))
  exact ⟨t.1 v,t.2 (lt_trans v (higher _))⟩

theorem spare {b : M} (l : lt (arrow a b) d) :
    le (S (yes a)) (S (Syntax.peak d)) ∧ le (S (no a)) (S (Syntax.peak d)) := by
  have k := lt_trans l (Syntax.peakBound d)
  rcases zero_or_succ (Syntax.peak d) with e|⟨u,e⟩
  · have q : lt (tower (S (S (S (num 0 : M))))) (pow (num 2) (num 3)) := by
      rw [Syntax.rise,Syntax.rise,Syntax.rise,Syntax.start,
        ← num_pow,← num_pow,← num_pow,← num_pow]
      exact num_lt.mpr (by decide)
    rw [e,add_zero] at k
    exact (not_lt_of_le (Syntax.powPair ..) (lt_trans k q)).elim
  rw [e,succ_add,add_succ] at k
  have t := within a _ _ (value a) u _ _ rfl rfl
  have v : lt a (tower (cap u)) := (smallerArrow k).1
  rw [e]
  exact ⟨Wire.succMono (t.1 v),Wire.succMono (t.2 (lt_trans v (higher _)))⟩

theorem checkedSpare (hp : lt (num 0) (Syntax.peak d)) (ok : I.References.Checked d c) :
    le (S (yes c)) (S (Syntax.peak d)) ∧ le (S (no c)) (S (Syntax.peak d)) := by
  have k := Syntax.below (a := c) (le_refl _)
    (Syntax.below (Syntax.checkedPrice ok) (Syntax.peakBound d))
  rcases zero_or_succ (Syntax.peak d) with e|⟨u,e⟩
  · rw [e] at hp
    exact (not_lt_zero _ hp).elim
  rw [e,succ_add,add_succ] at k
  have t := within c _ _ (value c) u _ _ rfl rfl
  have v : lt c (tower (cap u)) := lt_trans k (higher _)
  rw [e]
  exact ⟨Wire.succMono (t.1 v),Wire.succMono (t.2 (lt_trans v (higher _)))⟩

#print axioms checkedSpare
#print axioms spare
#print axioms fits
end LTF.TOP3.Command.Age.Rank
