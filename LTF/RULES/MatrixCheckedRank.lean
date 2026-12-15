import LTF.TOP3.MatrixRates

/-! The shorter age carrier is justified only on actual checked
conclusions and their real inference operands. The row encoding pays
for the additional two constructor layers that unchecked codes lack. -/
namespace LTF.RULES.MatrixCheckedRank
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.TOP3.Command.Age.Rank
open Syntax (tower higher smallerNeg smallerArrow smallerAll)
open LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {i a b c d r p t : M}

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


def CodeBound (p c : M) := lt c (tower (S (add p p)))

theorem fits (positive : lt (num 0) p) (bound : CodeBound p c) :
    le (Rank.yes c) p ∧ le (Rank.no c) p := by
  obtain ⟨u,eq⟩ := pos_is_succ positive
  have low : lt c (tower (S (S (S (add u u))))) := by
    simpa only [CodeBound,eq,succ_add,add_succ] using bound
  have exactRank := within c _ _ (Rank.value c) u _ _ rfl rfl
  have first : lt c (tower (cap u)) := lt_trans low (higher _)
  have yes := exactRank.1 first
  have no := exactRank.2 (lt_trans first (higher _))
  simpa only [eq] using And.intro yes no

/-- One actual arrow operand has one further constructor layer. Both
polarities, including the spare level needed by Choice, fit at p. -/
theorem spare (two : le (num 2) p) (bound : CodeBound p (arrow a b)) :
    le (S (Rank.yes a)) p ∧ le (S (Rank.no a)) p := by
  have positive : lt (num 1) p :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 2)) two
  obtain ⟨u,eq⟩ := lt_iff_add.mp positive
  have actual : p = S (S u) := by
    simpa only [numeral 0,succ_add,zero_add] using eq
  have parent : lt (arrow a b) (tower (S (S (S (S (S (add u u))))))) := by
    simpa only [CodeBound,actual,succ_add,add_succ] using bound
  have low : lt a (tower (cap u)) := (smallerArrow parent).1
  have exactRank := within a _ _ (Rank.value a) u _ _ rfl rfl
  have yes := Wire.succMono (exactRank.1 low)
  have no := Wire.succMono (exactRank.2 (lt_trans low (higher _)))
  simpa only [actual] using And.intro yes no

theorem segment (hit : Segment d t) (checked : Checked t c) :
    CodeBound (Syntax.peak d) c :=
  (Syntax.segmentCode (Syntax.peakBound d) hit checked).1

theorem checkedFits (positive : lt (num 0) (Syntax.peak d))
    (hit : Segment d t) (checked : Checked t c) :
    le (Rank.yes c) (Syntax.peak d) ∧ le (Rank.no c) (Syntax.peak d) :=
  fits positive (segment hit checked)

theorem checkedSpare (two : le (num 2) (Syntax.peak d))
    (hit : Segment d t) (checked : Checked t (arrow a b)) :
    le (S (Rank.yes a)) (Syntax.peak d) ∧ le (S (Rank.no a)) (Syntax.peak d) :=
  spare two (segment hit checked)

theorem below (low : lt a c) (bound : CodeBound p c) : CodeBound p a :=
  lt_trans low bound


/-- A non-universal outer constructor pays for the spare age level.
The bound is still the actual checked code bound; arbitrary codes
below the tape are not assigned this stronger rank estimate. -/
theorem spareNonUniversal (two : le (num 2) p) (bound : CodeBound p c)
    (noQuant : ∀ i a, c ≠ quant i a) :
    le (S (Rank.yes c)) p ∧ le (S (Rank.no c)) p := by
  have positive : lt (num 1) p :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 2)) two
  obtain ⟨u,eq⟩ := lt_iff_add.mp positive
  have actual : p = S (S u) := by
    simpa only [numeral 0,succ_add,zero_add] using eq
  have parent : lt c (tower (S (cap u))) := by
    simpa only [CodeBound,actual,cap,succ_add,add_succ] using bound
  have child (a : M) (small : lt a (tower (cap u))) :
      le (Rank.yes a) (S u) ∧ le (Rank.no a) (S u) := by
    have rank := within a _ _ (Rank.value a) u _ _ rfl rfl
    exact ⟨rank.1 small,rank.2 (lt_trans small (higher _))⟩
  have lowered : le (Rank.yes c) (S u) ∧ le (Rank.no c) (S u) := by
    by_cases nonleaf : Height.Nonleaf c
    · rcases nonleaf with ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨i,a,rfl⟩
      · have ranks := child a (smallerNeg parent)
        rw [(Rank.oppositeAt a).1,(Rank.oppositeAt a).2]
        exact ⟨ranks.2,ranks.1⟩
      · have sizes := smallerArrow parent
        have left := child a sizes.1
        have right := child b sizes.2
        have ranks := Rank.arrowAt a b
        exact ⟨ranks.1.high left.2 right.1,ranks.2.high left.1 right.2⟩
      · exact (noQuant i a rfl).elim
    rw [(Rank.leafAt nonleaf).1,(Rank.leafAt nonleaf).2]
    exact ⟨zero_le _,by rw [numeral 0]; exact Wire.succMono (zero_le _)⟩
  simpa only [actual] using
    And.intro (Wire.succMono lowered.1) (Wire.succMono lowered.2)

#print axioms spareNonUniversal
#print axioms fits
#print axioms spare
#print axioms checkedFits
#print axioms checkedSpare
end LTF.RULES.MatrixCheckedRank
