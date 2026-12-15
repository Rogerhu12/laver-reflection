import LTF.RULES.MatrixPairSyntax

/-! Exact signs and ranks of one biconditional with a binary
disjunction.  The statement applies to the existing matrix rows
at one actual state. -/
namespace LTF.RULES.MatrixBooleanThree
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open MatrixPairSyntax (both either)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d K R B v j a b c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {atom : M → M → M → Prop} {e : Edit P}
  {w : StateAt L P K j}

def triple (a b c : M) := both (arrow a (either b c)) (arrow (either b c) a)

theorem flipSmall (small : Small j a) : Small j (opposite a) := by
  exact ⟨by rw [(Rank.oppositeAt a).1]; exact small.2,
    by rw [(Rank.oppositeAt a).2]; exact small.1⟩

theorem arrowSmall (left : Small j a) (right : Small j b) : Small j (arrow a b) :=
  ⟨(Rank.arrowAt a b).1.high left.2 right.1,
    (Rank.arrowAt a b).2.high left.1 right.2⟩

theorem bothSmall (left : Small j a) (right : Small j b) : Small j (both a b) :=
  flipSmall (arrowSmall left (flipSmall right))

theorem tripleSmall (first : Small j a) (left : Small j b) (right : Small j c) :
    Small j (triple a b c) := by
  have branch := arrowSmall (flipSmall left) right
  exact bothSmall (arrowSmall first branch) (arrowSmall branch first)


theorem quantSmall (small : Small j a) : Small (S j) (quant b a) :=
  ⟨by rw [(Rank.universalAt b a).1]; exact Wire.succMono small.2,
    by rw [(Rank.universalAt b a).2]; exact le_trans small.2 (le_of_lt (lt_succ_self _))⟩

theorem raiseSmall (small : Small j a) (order : le j b) : Small b a :=
  ⟨le_trans small.1 order,le_trans small.2 order⟩

theorem spareOf (small : Small j a) (order : le (S j) b) : Spare b a :=
  ⟨le_trans (Wire.succMono small.1) order,le_trans (Wire.succMono small.2) order⟩

theorem bothNegative (lines : Lines L e atom K R B v d)
    (room : le (add R j) H) (low : lt (both a b) d)
    (small : Small j (both a b)) (no : Negative B v (both a b) w) :
    Negative B v a w ∨ Negative B v b w := by
  have outside := lt_trans (Height.negSmall _) low
  have outsideSmall := small.flip
  have yes := (lines.flipped w low (small.wide room)).2.mp no
  rcases (lines.joined w outside (outsideSmall.wide room) outsideSmall).1.mp yes with left|right
  · exact .inl left
  exact .inr ((lines.flipped w (argR outside)
    (outsideSmall.imp.2.wide room)).1.mp right)


theorem depthTriple (first : depth a = num 1) (left : depth b = num 1)
    (right : depth c = num 1) : depth (triple a b c) = num 20 := by
  simp only [triple,both,either,depthNeg,depthImp,first,left,right,← numeral,← num_add]

theorem negative (lines : Lines L e atom K R B v d)
    (room : le (add R j) H) (low : lt (triple a b c) d)
    (small : Small j (triple a b c)) (no : Negative B v (triple a b c) w) :
    (Positive B v a w ∧ Negative B v b w ∧ Negative B v c w) ∨
      ((Positive B v b w ∨ Positive B v c w) ∧ Negative B v a w) := by
  let A := a
  let B₀ := b
  let C₀ := c
  let D := either B₀ C₀
  let F := arrow A D
  let G := arrow D A
  have rootLow : lt (opposite (arrow F (opposite G))) d := low
  have rootSmall : Small j (opposite (arrow F (opposite G))) := small
  have outerLow := lt_trans (Height.negSmall _) rootLow
  have outerSmall := rootSmall.flip
  have leftLow := argL outerLow
  have leftSmall := outerSmall.imp.1
  have rightNegLow := argR outerLow
  have rightLow := lt_trans (Height.negSmall _) rightNegLow
  have rightNegSmall := outerSmall.imp.2
  have rightSmall := rightNegSmall.flip
  have disjLow := argR leftLow
  have disjSmall := leftSmall.imp.2
  have leftNegLow := argL disjLow
  have leftNegSmall := disjSmall.imp.1
  have forward (bad : Negative B v F w) :
      Positive B v A w ∧ Negative B v B₀ w ∧ Negative B v C₀ w := by
    obtain ⟨yes,no⟩ := (lines.joined w leftLow (leftSmall.wide room) leftSmall).2.mp bad
    obtain ⟨flipped,noRight⟩ :=
      (lines.joined w disjLow (disjSmall.wide room) disjSmall).2.mp no
    exact ⟨yes,(lines.flipped w leftNegLow (leftNegSmall.wide room)).1.mp flipped,noRight⟩
  have backward (bad : Negative B v G w) :
      (Positive B v B₀ w ∨ Positive B v C₀ w) ∧ Negative B v A w := by
    obtain ⟨yes,no⟩ := (lines.joined w rightLow (rightSmall.wide room) rightSmall).2.mp bad
    refine ⟨?_,no⟩
    rcases (lines.joined w disjLow (disjSmall.wide room) disjSmall).1.mp yes with left|right
    · exact .inl ((lines.flipped w leftNegLow (leftNegSmall.wide room)).2.mp left)
    exact .inr right
  have yes := (lines.flipped w rootLow (rootSmall.wide room)).2.mp no
  rcases (lines.joined w outerLow (outerSmall.wide room) outerSmall).1.mp yes with left|right
  · exact .inl (forward left)
  exact .inr (backward ((lines.flipped w rightNegLow (rightNegSmall.wide room)).1.mp right))

#print axioms negative
#print axioms depthTriple
end LTF.RULES.MatrixBooleanThree
