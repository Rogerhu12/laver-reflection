import LTF.RULES.MatrixAliases

/-! Atomic arithmetic for representatives obtained from the real
natural-number guards.  The comparison book is unchanged.  In particular,
membership uses an actual age decrease before the higher representative
comparison is consumed.  Every cost below is an original Space interval. -/
namespace LTF.RULES.MatrixAliasAtoms
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize Trace)
open Heredity (Graded)
open Names (beta)
open MatrixAliases (Alias indexFalls)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K B v j i x k n m : M}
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
  (room : le (add (spanSize (S K)) j) H) (positive : lt (num 0) h)
include book lines room positive

theorem equalPositive (low : lt (equal i x) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 4) w z)
    (yes : Positive B v (equal i x) w) : n = m := by
  obtain ⟨a,atA,oldN,nearA⟩ := left
  obtain ⟨c,atC,oldM,nearC⟩ := right
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have bound : le k (S K) := le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  have higher := Scale.incLe (indexBound link)
  have eq := J.restrict higher (le_of_lt (lt_succ_self k))
    (sight (w := w) (J.low higher)) (valid.ok atA) (valid.ok atC)
    ((book.eqHere (w := w) lines low link atA atC).mp yes)
  have paid : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (add (num 2) (num 2)) w z := by
    rw [← num_add]
    exact path
  obtain ⟨u,first,last⟩ := (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).split
    (n := num 2) (m := num 2) paid
  have firstTime := Trace.ofStep first.1
  have lastTime := Trace.ofStep last.1
  rw [numeral 1,numeral 0] at firstTime lastTime
  have near := J.after bound firstTime (valid.ok atA) (valid.ok atC)
    (Heredity.Expiry.oldPresent g p oldM) eq nearC
  exact J.number (Heredity.Expiry.restrictedOrigin g p) positive bound lastTime
    (firstTime.keep (valid.ok atA)) (MatrixOldNames.oldLater first.1 oldN)
    (MatrixOldNames.oldLater first.1 oldM)
    (firstTime.retain (A := J.level k) (J.low bound) (valid.ok atA)
      (Heredity.Expiry.oldPresent g p oldN) nearA) near

theorem memberPositive (low : lt (LTF.H.pack 1 [i,x]) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 4) w z)
    (yes : Positive B v (LTF.H.pack 1 [i,x]) w) : lt n m := by
  obtain ⟨a,atA,oldN,nearA⟩ := left
  obtain ⟨c,atC,oldM,nearC⟩ := right
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have bound : le k (S K) := le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  have paid : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (add (num 1) (num 3)) w z := by
    rw [← num_add]
    exact path
  obtain ⟨u,first,last⟩ := (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).split
    (n := num 1) (m := num 3) paid
  obtain ⟨q,atIndex⟩ := Stack.link (zero_le _) u.2.property
  have first' : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (num 0)) w u := by
    rw [← numeral 0]
    exact first
  have drop := indexFalls link atIndex first'
  have firstTime := Trace.ofStep first.1
  have lastTime := Trace.ofStep last.1
  rw [numeral 2,numeral 1,numeral 0] at lastTime
  have atA' : Env.At d b u.1.arg i a := by rw [first.1.2.1]; exact atA
  have atC' : Env.At d b u.1.arg x c := by rw [first.1.2.1]; exact atC
  have oldN' := MatrixOldNames.oldLater first.1 oldN
  have oldM' := MatrixOldNames.oldLater first.1 oldM
  have nearA' := firstTime.retain (A := J.level k) (J.low bound)
    (valid.ok atA) (Heredity.Expiry.oldPresent g p oldN) nearA
  have nearC' := firstTime.retain (A := J.level k) (J.low bound)
    (valid.ok atC) (Heredity.Expiry.oldPresent g p oldM) nearC
  have lowA := J.restrict bound (le_of_lt drop) (firstTime.ends (J.low bound))
    (firstTime.keep (valid.ok atA)) (Heredity.Expiry.oldPresent g p oldN') nearA'
  have carried : Positive B v (LTF.H.pack 1 [i,x]) u :=
    (Further.step room first).carry room (lines _ low).1.1
      (by rw [(Rank.leafAt (notNode (by decide : 1 < 2) i x)).1]; exact zero_le _) yes
  exact J.positive (Heredity.Expiry.restrictedOrigin g p) positive bound drop lastTime
    (firstTime.keep (valid.ok atA)) (firstTime.keep (valid.ok atC)) oldN' oldM'
    lowA nearC' ((book.memHere (w := u) lines low atIndex atA' atC').mp carried)

theorem equalNegative (one : le (S (num 0)) j)
    (low : lt (equal i x) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 2) w z)
    (no : Negative B v (equal i x) w) : n ≠ m := by
  intro same
  subst m
  obtain ⟨a,atA,oldN,nearA⟩ := left
  obtain ⟨c,atC,oldM,nearC⟩ := right
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have bound : le k (S K) := le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  have time := Trace.ofStep path.1
  rw [numeral 1,numeral 0] at time
  have reverse := J.symm bound (time.starts (J.low bound)) (valid.ok atC)
    (Heredity.Expiry.oldPresent g p oldN) nearC
  have eq := J.after bound time (valid.ok atA)
    (Heredity.Expiry.oldPresent g p oldN) (valid.ok atC) nearA reverse
  obtain ⟨q,atIndex⟩ := Stack.link (zero_le _) z.2.property
  have path' : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (num 1)) w z := by
    rw [← numeral 1]
    exact path
  have drop := indexFalls link atIndex path'
  have lowEq := J.restrict bound (succ_le_of_lt drop) (time.ends (J.low bound))
    (time.keep (valid.ok atA)) (time.keep (valid.ok atC)) eq
  have atA' : Env.At d b z.1.arg i a := by rw [path.1.2.1]; exact atA
  have atC' : Env.At d b z.1.arg x c := by rw [path.1.2.1]; exact atC
  have small := MatrixNumeralRead.leafSmall one (notNode (by decide : 0 < 2) i x)
  have carried : Negative B v (equal i x) z :=
    (Further.step room path).carry room (lines _ low).2.1 small.2 no
  exact lines.clash z (book.leaves (Heredity.Expiry.finite g p) d) room low small
    ((book.eqHere (w := z) lines low atIndex atA' atC').mpr lowEq) carried

theorem memberNegative (one : le (S (num 0)) j)
    (low : lt (LTF.H.pack 1 [i,x]) d) (link : Index w k)
    (left : Alias J w k i n) (right : Alias J w k x m)
    (path : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 5) w z)
    (no : Negative B v (LTF.H.pack 1 [i,x]) w) : ¬ lt n m := by
  intro less
  obtain ⟨a,atA,oldN,nearA⟩ := left
  obtain ⟨c,atC,oldM,nearC⟩ := right
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have bound : le k (S K) := le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  have paid : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (add (num 1) (num 4)) w z := by
    rw [← num_add]
    exact path
  obtain ⟨u,first,last⟩ := (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).split
    (n := num 1) (m := num 4) paid
  obtain ⟨q,atIndex⟩ := Stack.link (zero_le _) u.2.property
  have first' : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (num 0)) w u := by
    rw [← numeral 0]
    exact first
  have drop := indexFalls link atIndex first'
  have lowIndex : le q (S K) := le_trans (le_of_lt drop) bound
  have firstTime := Trace.ofStep first.1
  have atA' : Env.At d b u.1.arg i a := by rw [first.1.2.1]; exact atA
  have atC' : Env.At d b u.1.arg x c := by rw [first.1.2.1]; exact atC
  have oldN' := MatrixOldNames.oldLater first.1 oldN
  have oldM' := MatrixOldNames.oldLater first.1 oldM
  have aOk := firstTime.keep (valid.ok atA)
  have cOk := firstTime.keep (valid.ok atC)
  have nOk := Heredity.Expiry.oldPresent g p oldN'
  have mOk := Heredity.Expiry.oldPresent g p oldM'
  have nearA' := firstTime.retain (A := J.level k) (J.low bound)
    (valid.ok atA) (Heredity.Expiry.oldPresent g p oldN) nearA
  have nearC' := firstTime.retain (A := J.level k) (J.low bound)
    (valid.ok atC) (Heredity.Expiry.oldPresent g p oldM) nearC
  have reverseA := J.symm bound (firstTime.ends (J.low bound)) aOk nOk nearA'
  have reverseC := J.symm bound (firstTime.ends (J.low bound)) cOk mOk nearC'
  have literal : (J.mem q).holds (beta n,beta m) u.1.col :=
    (J.atBeta (Heredity.Expiry.restrictedOrigin g p) oldM').mpr
      ⟨n,less,J.refl lowIndex (sight (w := u) (J.low lowIndex)) nOk⟩
  have small := MatrixNumeralRead.leafSmall one (notNode (by decide : 1 < 2) i x)
  have carried : Negative B v (LTF.H.pack 1 [i,x]) u :=
    (Further.step room first).carry room (lines _ low).2.1 small.2 no
  have paidTime : Trace L (add (S (num 0)) (num 3)) u.1.col z.1.col := by
    rw [← numeral 0,← num_add]
    exact Trace.ofStep last.1
  obtain ⟨D,blindTime,finalTime⟩ := paidTime.split aOk
  have denied := book.memNo (w := u) lines low atIndex atA' atC' carried blindTime
  rw [numeral 2,numeral 1,numeral 0] at finalTime
  exact J.replaceMem bound drop finalTime
    (blindTime.keep nOk) (blindTime.keep mOk) (blindTime.keep aOk) (blindTime.keep cOk)
    (blindTime.retain (A := J.level k) (J.low bound) nOk aOk reverseA)
    (blindTime.retain (A := J.level k) (J.low bound) mOk cOk reverseC)
    (blindTime.retain (A := J.mem q) (J.low lowIndex) nOk mOk literal) denied

#print axioms equalPositive
#print axioms memberPositive
#print axioms equalNegative
#print axioms memberNegative
end LTF.RULES.MatrixAliasAtoms
