import LTF.RULES.MatrixSuccessorData
import LTF.RULES.MatrixBooleanThree

/-! The literal successor test closes at the current matrix index.
The predecessor is a retained higher-index representative and the
successor is the actual old successor name.  Membership replacement
uses four original steps; equality uses the first two of that interval. -/
namespace LTF.RULES.MatrixSuccessorBody
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize Trace)
open Heredity (Graded)
open Names (beta succTest)
open MatrixPairSyntax (member)
open MatrixSuccessorData (Ahead)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v j i k r n a m x y u₀ u₁ : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

variable (book : Book J U)
  (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt L raw U d b) K (spanSize (S K)) B v d)
include book lines

private theorem memberConflict (low : lt (member i k) d)
    (link : Index w a) (bound : le m (S K)) (gap : lt a m)
    (atX : Env.At d b w.1.arg i x) (atY : Env.At d b w.1.arg k y)
    (left : (Heredity.Expiry.slots g p).ok (w.1.col (num 0)) u₀)
    (right : (Heredity.Expiry.slots g p).ok (w.1.col (num 0)) u₁)
    (nearLeft : (J.level m).holds (u₀,x) w.1.col)
    (nearRight : (J.level m).holds (u₁,y) w.1.col)
    (yes : (J.mem a).holds (u₀,u₁) w.1.col)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 4) w z)
    (no : Negative B v (member i k) w) : False := by
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have current : le a (S K) := le_trans (le_of_lt gap) bound
  have paid : Trace L (add (S (num 0)) (num 3)) w.1.col z.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep path.1
  obtain ⟨D,first,last⟩ := paid.split (valid.ok atX)
  have denied := book.memNo (w := w) lines low link atX atY no first
  rw [numeral 2,numeral 1,numeral 0] at last
  exact J.replaceMem bound gap last
    (first.keep left) (first.keep right) (first.keep (valid.ok atX)) (first.keep (valid.ok atY))
    (first.retain (A := J.level m) (J.low bound) left (valid.ok atX) nearLeft)
    (first.retain (A := J.level m) (J.low bound) right (valid.ok atY) nearRight)
    (first.retain (A := J.mem a) (J.low current) left right yes) denied

theorem close (room : le (add (spanSize (S K)) j) H)
    (positive : lt (num 0) h) (one : le (S (num 0)) j)
    (low : lt (succTest i k r) d)
    (ahead : Ahead J w i n) (next : AtOld w k (beta (S n)))
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 4) w z)
    (no : Negative B v (succTest i k r) w) : False := by
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨m,bound,⟨x,atX,old,near⟩,gapAt⟩ := ahead
  obtain ⟨a,link⟩ := Stack.link (zero_le _) w.2.property
  have gap := gapAt a link
  have current : le a (S K) := le_trans (le_of_lt gap) bound
  have outerLow := lt_trans (Height.negSmall _) low
  have forwardLow := argL outerLow
  have nextLow : lt (member r k) d := argL forwardLow
  have branchLow := argR forwardLow
  have oldLow : lt (member r i) d := lt_trans (Height.negSmall _) (argL branchLow)
  have eqLow : lt (equal r i) d := argR branchLow
  have argumentLow : lt r d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) nextLow
  obtain ⟨y,atY⟩ := valid.get argumentLow
  have xOk := valid.ok atX
  have yOk := valid.ok atY
  have nOk := Heredity.Expiry.oldPresent g p old
  have nextOk := Heredity.Expiry.oldPresent g p next.2
  have smallNext := MatrixNumeralRead.leafSmall one (notNode (by decide : 1 < 2) r k)
  have smallOld := MatrixNumeralRead.leafSmall one (notNode (by decide : 1 < 2) r i)
  have smallEq := MatrixNumeralRead.leafSmall one (notNode (by decide : 0 < 2) r i)
  have small : Small j (MatrixBooleanThree.triple (member r k) (member r i) (equal r i)) :=
    MatrixBooleanThree.tripleSmall smallNext smallOld smallEq
  have paid : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (add (num 2) (num 2)) w z := by
    rw [← num_add]
    exact path
  obtain ⟨u,firstTwo,lastTwo⟩ := (Space L
    (Env.slots (Heredity.Expiry.finite g p) d) K j).split
      (n := num 2) (m := num 2) paid
  rcases MatrixBooleanThree.negative lines room low small no with
      ⟨yes,noOld,noEq⟩|⟨yes,noNext⟩
  · have literal := (MatrixSuccessorData.successor (J := J) old next.2).mp
      ((book.memHere (w := w) lines nextLow link atY next.1).mp yes)
    rcases literal with memberOld|equalOld
    · exact memberConflict book lines oldLow link bound gap atY atX yOk nOk
        (J.refl bound (sight (w := w) (J.low bound)) yOk)
        (J.symm bound (sight (w := w) (J.low bound)) xOk nOk near)
        memberOld path noOld
    have left : MatrixAliases.Alias J w a r n := ⟨y,atY,old,equalOld⟩
    have right : MatrixAliases.Alias J w a i n :=
      ⟨x,atX,old,J.restrict bound (le_of_lt gap)
        (sight (w := w) (J.low bound)) xOk nOk near⟩
    exact MatrixAliasAtoms.equalNegative book lines room positive one eqLow link
      left right firstTwo noEq rfl
  rcases yes with memberOld|equalOld
  · have memberOld := (book.memHere (w := w) lines oldLow link atY atX).mp memberOld
    have paidTime : Trace L (add (S (num 0)) (num 3)) w.1.col z.1.col := by
      rw [← numeral 0,← num_add]
      exact Trace.ofStep path.1
    obtain ⟨D,first,last⟩ := paidTime.split yOk
    have denied := book.memNo (w := w) lines nextLow link atY next.1 noNext first
    have up := le_of_lt (first.forward.before (zero_le _) (zero_le _))
    have old' : Names.Ok s (D (num 0)) (beta n) :=
      ⟨first.stop.bound (zero_le _),old.2.mono up up⟩
    have next' : Names.Ok s (D (num 0)) (beta (S n)) :=
      ⟨first.stop.bound (zero_le _),next.2.2.mono up up⟩
    have excluded := MatrixSuccessorData.predecessorDenied positive
      (first.stop.cut (J.forbid current)) old' next' denied
    rw [numeral 2,numeral 1,numeral 0] at last
    exact J.replaceMem bound gap last
      (first.keep yOk) (first.keep xOk) (first.keep yOk) (first.keep nOk)
      (first.retain (A := J.level m) (J.low bound) yOk yOk
        (J.refl bound (sight (w := w) (J.low bound)) yOk))
      (first.retain (A := J.level m) (J.low bound) xOk nOk near)
      (first.retain (A := J.mem a) (J.low current) yOk xOk memberOld) excluded
  have higher := Scale.incLe (indexBound link)
  have equalOld := (book.eqHere (w := w) lines eqLow link atY atX).mp equalOld
  have lifted := J.restrict bound (succ_le_of_lt gap)
    (sight (w := w) (J.low bound)) xOk nOk near
  have time := Trace.ofStep firstTwo.1
  rw [numeral 1,numeral 0] at time
  have same := J.after higher time yOk xOk nOk equalOld lifted
  obtain ⟨q,lastIndex⟩ := Stack.link (zero_le _) u.2.property
  have firstTwo' : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (num 1)) w u := by
    rw [← numeral 1]
    exact firstTwo
  have drop := MatrixAliases.indexFalls link lastIndex firstTwo'
  have lower := J.restrict higher (le_of_lt (lt_trans drop (lt_succ_self _)))
    (time.ends (J.low higher)) (time.keep yOk) (time.keep nOk) same
  have old' := MatrixOldNames.oldLater firstTwo.1 old
  have next' := MatrixOldNames.later next firstTwo
  have atY' : Env.At d b u.1.arg r y := by rw [firstTwo.1.2.1]; exact atY
  have yesNext := (book.memHere (w := u) lines nextLow lastIndex atY' next'.1).mpr
    ((MatrixSuccessorData.successor (J := J) old' next'.2).mpr (.inr lower))
  have noNext' := (Further.step room firstTwo).carry room (lines _ nextLow).2.1 smallNext.2 noNext
  exact lines.clash u (book.leaves (Heredity.Expiry.finite g p) d) room nextLow
    smallNext yesNext noNext'

#print axioms close
end LTF.RULES.MatrixSuccessorBody
