import LTF.TOP3.RankUnique
import LTF.TOP3.SyntaxPolarity

/-! The exact structural ranks are bounded by the two arithmetic
estimates without comparing the actual variable names. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {K a b c d e g h i j k m n p q r t u v w x y z : M}

theorem oppositeAt (a : M) : yes (opposite a) = no a ∧ no (opposite a) = yes a :=
  unique (value _) (flip (value a))

theorem universalAt (i a : M) :
    yes (quant i a) = S (no a) ∧ no (quant i a) = no a :=
  unique (value _) (binder i (value a))

theorem arrowAt (a b : M) :
    Higher (no a) (yes b) (yes (arrow a b)) ∧ Higher (yes a) (no b) (no (arrow a b)) := by
  obtain ⟨x,f⟩ := Higher.total (no a) (yes b)
  obtain ⟨y,g⟩ := Higher.total (yes a) (no b)
  obtain ⟨p,q⟩ := unique (value _) (implies (value a) (value b) f g)
  rw [p,q]
  exact ⟨f,g⟩

theorem leafAt (h : ¬ Nonleaf c) : yes c = num 0 ∧ no c = num 1 :=
  unique (value _) (leaf h)

def Limited (c : M) :=
  ∀ x y u v, Graph c x y → Syntax.pos c = u → Syntax.neg c = v →
    le x (S u) ∧ le y (S v)

theorem limitedDef : Definable (Limited (M := M)) := by
  unfold Definable Limited le S
  repeat' first
    | apply dpGraph
    | apply app₂ (Syntax.bandDef (num 0))
    | apply app₂ (Syntax.bandDef (num 1))
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem upper (c : M) :
    le (yes c) (S (Syntax.pos c)) ∧ le (no c) (S (Syntax.neg c)) := by
  suffices Limited c from this _ _ _ _ (value c) rfl rfl
  apply strong_induction_on c limitedDef
  intro t ih x y u v g p q
  rw [← p,← q]
  have sub (a : M) (h : lt a t) (i j : M) (e : Graph a i j) :=
    ih a h i j _ _ e rfl rfl
  by_cases h : Nonleaf t
  · rcases h with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · have z := sub a (Height.negSmall _) _ _ (readFlip g)
      have k := Syntax.flipCost a
      exact ⟨le_trans z.2 (Wire.succMono k.1),le_trans z.1 (Wire.succMono k.2)⟩
    · obtain ⟨i,j,m,k,l,r,f,w⟩ := readImp g
      have c₁ := sub a (Height.left ..) _ _ l
      have c₂ := sub b (Height.right ..) _ _ r
      have e := Syntax.implicationCost a b
      exact ⟨f.high (le_trans c₁.2 (Wire.succMono e.1.1))
        (le_trans c₂.1 (Wire.succMono e.1.2)),
        w.high (le_trans c₁.1 (Wire.succMono e.2.1))
          (le_trans c₂.2 (Wire.succMono e.2.2))⟩
    obtain ⟨b,k,rfl⟩ := readAll g
    have r := (sub a (Height.sub ..) _ _ k).2
    have e := Syntax.universalCost i a
    exact ⟨Wire.succMono (le_trans r e.1),le_trans r (Wire.succMono e.2)⟩
  obtain ⟨rfl,rfl⟩ := readLeaf g h
  rw [numeral 0]
  exact ⟨zero_le _,Wire.succMono (zero_le _)⟩

open LTF.I.References

theorem checked (p : Segment d t) (q : Checked t c) :
    le (yes c) (S (Syntax.peak d)) ∧ le (no c) (S (Syntax.peak d)) := by
  have l := Syntax.segmentCosts p q
  exact ⟨le_trans (upper c).1 (Wire.succMono l.1),
    le_trans (upper c).2 (Wire.succMono l.2.1)⟩

#print axioms upper
#print axioms checked
end LTF.TOP3.Command.Age.Rank
