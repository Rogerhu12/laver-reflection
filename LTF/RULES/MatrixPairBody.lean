import LTF.RULES.MatrixPairRead
import LTF.RULES.MatrixPairSyntax

/-! A negative pairing biconditional is impossible after one actual
step. Membership supplies a comparison at the old zeroth index, which
then reaches the equality label at the decreased index. The converse
uses restriction at the original state. -/
namespace LTF.RULES.MatrixPairBody
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open MatrixPairSyntax (member either both body)
open MatrixTracked (Tracked)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v a i j k r x y z X : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {atom : M → M → M → Prop} {e : Edit P}
  {w : StateAt L P K a}

theorem negativeShape (lines : Lines L e atom K R B v d)
    (room : le (add R a) H) (low : lt (body i j k r) d)
    (small : Small a (body i j k r))
    (no : Negative B v (body i j k r) w) :
    (Positive B v (member r k) w ∧ Negative B v (equal r i) w ∧
      Negative B v (equal r j) w) ∨
    ((Positive B v (equal r i) w ∨ Positive B v (equal r j) w) ∧
      Negative B v (member r k) w) := by
  let A := member r k
  let B₀ := equal r i
  let C₀ := equal r j
  let D := either B₀ C₀
  let F := arrow A D
  let G := arrow D A
  have rootLow : lt (opposite (arrow F (opposite G))) d := low
  have rootSmall : Small a (opposite (arrow F (opposite G))) := small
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

variable {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {C : Chain T h H l X} {U : M → M → Prop}
  {J : Scale C.series (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {base : Point C.series (Env.slots (Heredity.Expiry.finite g p) d)}
  {u t₁ : StateAt C.series (Env.slots (Heredity.Expiry.finite g p) d) K (Syntax.peak d)}

theorem close (book : Book J U)
    (lines : Lines C.series (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt C.series raw U d b) K (spanSize (S K)) B v d)
    (room : le (add (spanSize (S K)) (Syntax.peak d)) H)
    (one : le (S (num 0)) (Syntax.peak d)) (low : lt (body i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r)
    (left : Env.At d b base.arg i x) (right : Env.At d b base.arg j z)
    (rep : MatrixPairRead.PairAt base x z y) (tracked : Tracked base y k r u)
    (step : (Space C.series (Env.slots (Heredity.Expiry.finite g p) d)
      K (Syntax.peak d)).Step (num 1) u t₁)
    (no : Negative B v (body i j k r) u) : False := by
  obtain ⟨q,track⟩ := tracked
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (u.1.col (num 0)) u.1.arg := u.1.valid
  have atX := track.kept i ik ir x left
  have atZ := track.kept j jk jr z right
  have outerLow := lt_trans (Height.negSmall _) low
  have forwardLow := argL outerLow
  have memLow : lt (member r k) d := argL forwardLow
  have disjLow := argR forwardLow
  have eqLeftLow : lt (equal r i) d := lt_trans (Height.negSmall _) (argL disjLow)
  have eqRightLow : lt (equal r j) d := argR disjLow
  have argumentLow : lt r d :=
    lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) memLow
  obtain ⟨a,atA⟩ := valid.get argumentLow
  obtain ⟨n,index⟩ := Stack.link (zero_le _) u.2.property
  have bound : le n (S K) := le_trans (indexBound (w := u) index) (le_of_lt (lt_succ_self _))
  have reading := MatrixPairRead.read book rep (Env.Good.ok base.valid left)
    (Env.Good.ok base.valid right) track bound (valid.ok atA)
  have one' : le (num 1) (Syntax.peak d) := by rw [numeral 0]; exact one
  have small : Small (Syntax.peak d) (body i j k r) :=
    ⟨le_trans (MatrixPairSyntax.bodyBound (i := i) (j := j) (k := k) (r := r)).1 one',
      le_trans (MatrixPairSyntax.bodyBound (i := i) (j := j) (k := k) (r := r)).2 one'⟩
  have closeEq (i value : M) (low : lt (equal r i) d)
      (atV : Env.At d b u.1.arg i value) (near : (J.level n).holds (a,value) u.1.col)
      (no : Negative B v (equal r i) u) : False := by
    have small := MatrixNumeralRead.leafSmall one (notNode (by decide : 0 < 2) r i)
    have yes := MatrixPairRead.equalAfter book lines low index atA atV near step
    have retained := (Further.step room step).carry room (lines _ low).2.1 small.2 no
    exact lines.clash t₁ (book.leaves (Heredity.Expiry.finite g p) d) room low small yes retained
  rcases negativeShape lines room low small no with ⟨yes,noLeft,noRight⟩|⟨yes,noMem⟩
  · have near := reading.mp ((book.memHere (w := u) lines memLow index atA track.value).mp yes)
    rcases near with near|near
    · exact closeEq i (P.push q x) eqLeftLow atX near noLeft
    exact closeEq j (P.push q z) eqRightLow atZ near noRight
  have higher := Scale.incLe (indexBound (w := u) index)
  have readEq (i value : M) (low : lt (equal r i) d) (atV : Env.At d b u.1.arg i value)
      (yes : Positive B v (equal r i) u) : (J.level n).holds (a,value) u.1.col :=
    J.restrict higher (le_of_lt (lt_succ_self n)) (sight (w := u) (J.low higher))
      (valid.ok atA) (valid.ok atV) ((book.eqHere (w := u) lines low index atA atV).mp yes)
  have near : (J.mem n).holds (a,P.push q y) u.1.col := by
    rcases yes with yes|yes
    · exact reading.mpr (.inl (readEq i (P.push q x) eqLeftLow atX yes))
    exact reading.mpr (.inr (readEq j (P.push q z) eqRightLow atZ yes))
  exact lines.clash u (book.leaves (Heredity.Expiry.finite g p) d) room memLow
    (MatrixNumeralRead.leafSmall one (notNode (by decide : 1 < 2) r k))
    ((book.memHere (w := u) lines memLow index atA track.value).mpr near) noMem

#print axioms negativeShape
#print axioms close
end LTF.RULES.MatrixPairBody
