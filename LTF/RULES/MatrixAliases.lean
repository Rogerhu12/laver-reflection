import LTF.RULES.MatrixNumeralRead

/-! Natural-number representatives on the original matrix.  A guard
gives a representative at the very zeroth age used by its membership
label.  Representatives survive common extensions as prefix predicates;
a positive stack interval strictly decreases the zeroth age. -/
namespace LTF.RULES.MatrixAliases
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta omega)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x k a n m r : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}

theorem indexFalls {w z : StateAt L P K j}
    (first : Index w k) (last : Index z a)
    (step : (Space L P K j).Step (S n) w z) : lt a k := by
  obtain ⟨u,eq,view⟩ := first
  have ueq : j = u := by simpa only [zero_add] using eq
  subst u
  obtain ⟨v,eq',view'⟩ := last
  have veq : j = v := by simpa only [zero_add] using eq'
  subst v
  have start : Stack.Live K (add (num 0) j) w.2.val := by
    rw [zero_add]
    exact w.2.property
  have finish : Stack.Live K (add (num 0) j) z.2.val := by
    rw [zero_add]
    exact z.2.property
  have walk : Stack.Walk (add (num 0) j) (S n) w.2.val z.2.val := by
    rw [zero_add]
    exact step.2
  obtain ⟨q,path,_⟩ := Stack.projects K (num 0) j w.2.val z.2.val k a n
    start finish view view' walk
  rw [Stack.walkZero] at path
  rw [path,add_comm,add_succ]
  exact lt_succ.mpr (le_add_right ..)

theorem indexBelow {w z : StateAt L P K j}
    (first : Index w k) (last : Index z a) (reach : Further R w z) : le a k :=
  Stack.pushZero.mp (first.push last w.2.property z.2.property reach.1)

variable {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

def Alias (J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K))
    (w : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j) (k i n : M) :=
  ∃ x, Env.At d b w.1.arg i x ∧ Names.Ok s (w.1.col (num 0)) (beta n) ∧
    (J.level k).holds (x,beta n) w.1.col

theorem Alias.later (alias : Alias J w k i n) (bound : le k (S K))
    (step : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step m w z) :
    Alias J z k i n := by
  obtain ⟨x,atName,old,near⟩ := alias
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  exact ⟨x,by rw [step.1.2.1]; exact atName,MatrixOldNames.oldLater step.1 old,
    (Relative.Trace.ofStep step.1).retain (A := J.level k) (J.low bound)
      (valid.ok atName) (Heredity.Expiry.oldPresent g p old) near⟩

theorem Alias.reduce (alias : Alias J w k i n) (bound : le k (S K))
    (order : le a k) : Alias J w a i n := by
  obtain ⟨x,atName,old,near⟩ := alias
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  exact ⟨x,atName,old,J.restrict bound order (sight (w := w) (J.low bound))
    (valid.ok atName) (Heredity.Expiry.oldPresent g p old) near⟩

private def fixed (positive : lt (num 0) h) (height : le (spanSize k) r)
    (room : lt (num 0) r) (i n : M) :
    Prefix (Env.slots (Heredity.Expiry.finite g p) d) r where
  holds a C := ∃ x, Env.At d b a i x ∧ Names.Ok s (C (num 0)) (beta n) ∧
    (J.level k).holds (x,beta n) C
  move := by
    rintro C a q front valid row top ⟨x,atName,old,near⟩
    change Env.Good (Heredity.Expiry.slots g p) d b (C (num 0)) a at valid
    have low := (front.map top).bound (zero_le _)
    have same : (Heredity.Expiry.slots g p).push q (beta n) = beta n :=
      ((Heredity.Expiry.restrictedOrigin g p).step old row low).trans
        (Names.betaPush positive (lt_of_le_of_lt front.start old.1) row n)
    have moved := ((J.level k).weaken height).move (x := (x,beta n))
      front ⟨valid.ok atName,Heredity.Expiry.oldPresent g p old⟩ row top near
    change (J.level k).holds
      ((Heredity.Expiry.slots g p).push q x,(Heredity.Expiry.slots g p).push q (beta n))
      (image T q C) at moved
    rw [same] at moved
    have up := T.act_ge (le_of_lt old.1) q
    exact ⟨_,Env.moved (Heredity.Expiry.finite g p) valid row low atName,
      ⟨low,old.2.mono up up⟩,moved⟩
  raise := by
    rintro C D a front final valid eq high ⟨x,atName,old,near⟩
    change Env.Good (Heredity.Expiry.slots g p) d b (C (num 0)) a at valid
    refine ⟨x,atName,?_,?_⟩
    · rw [← eq _ room]
      exact old
    exact ((J.level k).weaken height).raise (x := (x,beta n))
      front final ⟨valid.ok atName,Heredity.Expiry.oldPresent g p old⟩ eq high near

theorem Alias.carried (alias : Alias J w k i n) (positive : lt (num 0) h)
    (bound : le k (S K)) (reach : Further (spanSize (S K)) w z) :
    Alias J z k i n := by
  have height : le (spanSize k) (add (spanSize (S K)) j) :=
    le_trans (Relative.spanLe bound) (le_add_right ..)
  have room : lt (num 0) (add (spanSize (S K)) j) :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  exact reach.2 (fixed (J := J) positive height room i n) alias

theorem Alias.current (alias : Alias J w k i n) (positive : lt (num 0) h)
    (first : Index w k) (last : Index z a)
    (reach : Further (spanSize (S K)) w z) : Alias J z a i n := by
  have bound : le k (S K) := le_trans (indexBound first) (le_of_lt (lt_succ_self _))
  exact (alias.carried positive bound reach).reduce bound (indexBelow first last reach)

theorem guarded (book : Book J U)
    (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (low : lt (LTF.H.pack 1 [i,x]) d) (link : Index w k)
    (old : AtOld w x (omega M)) (yes : Positive B v (LTF.H.pack 1 [i,x]) w) :
    ∃ n, Alias J w k i n := by
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have small : lt i d := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) low
  obtain ⟨a,atName⟩ := valid.get small
  obtain ⟨n,oldN,near⟩ :=
    (J.atOmega (Heredity.Expiry.restrictedOrigin g p) old.2).mp
      ((book.memHere (w := w) lines low link atName old.1).mp yes)
  exact ⟨n,a,atName,oldN,near⟩

theorem Alias.unique (left : Alias J w k i n) (right : Alias J w k i m)
    (positive : lt (num 0) h) (bound : le k (S K))
    (step : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step
      (S (S r)) w z) : n = m := by
  obtain ⟨x,atName,oldN,leftNear⟩ := left
  obtain ⟨y,atOther,oldM,rightNear⟩ := right
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  have same := valid.unique atOther atName
  subst y
  exact J.number (Heredity.Expiry.restrictedOrigin g p) positive bound
    (Relative.Trace.ofStep step.1) (valid.ok atName) oldN oldM leftNear rightNear

#print axioms indexFalls
#print axioms Alias.carried
#print axioms guarded
#print axioms Alias.unique
end LTF.RULES.MatrixAliases
