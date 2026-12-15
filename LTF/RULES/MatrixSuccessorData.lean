import LTF.RULES.MatrixAliasAtoms
import LTF.TOP3.NameInfLaw

/-! Data for the literal successor on the actual matrix.  An alias
obtained at the current age is retained one level above the new current
index after a real step.  That strict gap survives Further and edits
of other variables. -/
namespace LTF.RULES.MatrixSuccessorData
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize Trace)
open Heredity (Graded)
open Names (beta omega)
open MatrixAliases (Alias)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x k a n m r : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}
  {C : M → M}

theorem aliasEdited (alias : Alias J w k i n)
    (change : Update (Env.edit (Heredity.Expiry.finite g p) d) x w z)
    (different : i ≠ x) : Alias J z k i n := by
  obtain ⟨a,atA,old,near⟩ := alias
  refine ⟨a,(change.1.2.2 i different a).mp atA,?_,?_⟩
  · rw [← change.1.2.1]
    exact old
  rw [← change.1.2.1]
  exact near

def Ahead (J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K))
    (w : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j) (i n : M) :=
  ∃ k, le k (S K) ∧ Alias J w k i n ∧ ∀ a, Index w a → lt a k

theorem after (link : Index w k) (alias : Alias J w k i n)
    (step : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (S r) w z) :
    Ahead J z i n := by
  have bound : le k (S K) := le_trans (indexBound link) (le_of_lt (lt_succ_self _))
  exact ⟨k,bound,alias.later bound step,fun a next => MatrixAliases.indexFalls link next step⟩

theorem Ahead.carried (ahead : Ahead J w i n) (positive : lt (num 0) h)
    (reach : Further (spanSize (S K)) w z) : Ahead J z i n := by
  obtain ⟨k,bound,alias,gap⟩ := ahead
  refine ⟨k,bound,alias.carried positive bound reach,?_⟩
  intro a last
  obtain ⟨m,first⟩ := Stack.link (zero_le _) w.2.property
  exact lt_of_le_of_lt (MatrixAliases.indexBelow first last reach) (gap m first)

theorem Ahead.edited (ahead : Ahead J w i n)
    (change : Update (Env.edit (Heredity.Expiry.finite g p) d) x w z)
    (different : i ≠ x) : Ahead J z i n := by
  obtain ⟨k,bound,alias,gap⟩ := ahead
  refine ⟨k,bound,aliasEdited alias change different,?_⟩
  intro a last
  apply gap a
  unfold Index at last ⊢
  rw [change.2]
  exact last

theorem omegaCarried (positive : lt (num 1) h)
    (room : lt (num 0) (add R j)) (reach : Further R w z)
    (old : AtOld w i (omega M)) : AtOld z i (omega M) :=
  MatrixOldNames.carried (fun k base row => Names.omegaPush positive base row) room reach old

theorem memberOmega (book : Book J U)
    (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (low : lt (LTF.H.pack 1 [i,x]) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (omega M)) :
    Positive B v (LTF.H.pack 1 [i,x]) w := by
  obtain ⟨k,link⟩ := Stack.link (zero_le _) w.2.property
  have bound : le k (S K) := le_trans (indexBound (w := w) link) (le_of_lt (lt_succ_self _))
  exact (book.memHere (w := w) lines low link left.1 right.1).mpr
    ((J.atOmega (Heredity.Expiry.restrictedOrigin g p) right.2).mpr
      ⟨n,left.2,J.refl bound (sight (w := w) (J.low bound))
        (Heredity.Expiry.oldPresent g p left.2)⟩)

theorem installNext (old : Names.Ok s (w.1.col (num 0)) (beta n))
    (step : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step (num 1) w z)
    (low : lt i d) :
    ∃ u, Update (Env.edit (Heredity.Expiry.finite g p) d) i z u ∧
      AtOld u i (beta (S n)) := by
  have next := (Names.betaNext old.2).1
  have bigger := succ_le_of_lt ((Point.forward step.1 zero_lt_one).before (zero_le _) (zero_le _))
  exact MatrixOldNames.install z low
    ⟨z.1.front.bound (zero_le _),next.mono bigger bigger⟩

theorem successor (old : Names.Ok s (C (num 0)) (beta n))
    (next : Names.Ok s (C (num 0)) (beta (S n))) :
    (J.mem a).holds (x,beta (S n)) C ↔
      (J.mem a).holds (x,beta n) C ∨ (J.level a).holds (x,beta n) C := by
  constructor
  · rintro ⟨z,entry,near⟩
    obtain ⟨valid,member⟩ := ((Heredity.Expiry.restrictedOrigin g p).entry next z).mp entry
    rcases (H6.History.successor n z).mp member with before|same
    · exact .inl ⟨z,((Heredity.Expiry.restrictedOrigin g p).entry old z).mpr ⟨valid,before⟩,near⟩
    rw [same] at near
    exact .inr near
  rintro (⟨z,entry,near⟩|near)
  · obtain ⟨valid,member⟩ := ((Heredity.Expiry.restrictedOrigin g p).entry old z).mp entry
    exact ⟨z,((Heredity.Expiry.restrictedOrigin g p).entry next z).mpr
      ⟨valid,(H6.History.successor n z).mpr (.inl member)⟩,near⟩
  exact ⟨beta n,((Heredity.Expiry.restrictedOrigin g p).entry next _).mpr
    ⟨old,(H6.History.successor n _).mpr (.inr rfl)⟩,near⟩

theorem predecessorDenied (positive : lt (num 0) h)
    (front : Front s h (S (spanSize a)) C)
    (old : Names.Ok s (C (num 0)) (beta n))
    (next : Names.Ok s (C (num 0)) (beta (S n)))
    (no : (J.mem a).deny.holds (x,beta (S n)) C) :
    (J.mem a).deny.holds (x,beta n) C := by
  intro q row top yes
  have low := (front.map top).bound (zero_le _)
  have base : lt h s := lt_of_le_of_lt front.start old.1
  have fixed : (Heredity.Expiry.slots g p).push q (beta n) = beta n :=
    ((Heredity.Expiry.restrictedOrigin g p).step old row low).trans
      (Names.betaPush positive base row n)
  have fixedNext : (Heredity.Expiry.slots g p).push q (beta (S n)) = beta (S n) :=
    ((Heredity.Expiry.restrictedOrigin g p).step next row low).trans
      (Names.betaPush positive base row (S n))
  change (J.mem a).holds
    ((Heredity.Expiry.slots g p).push q x,(Heredity.Expiry.slots g p).push q (beta n))
    (image T q C) at yes
  rw [fixed] at yes
  apply no q row top
  change (J.mem a).holds
    ((Heredity.Expiry.slots g p).push q x,(Heredity.Expiry.slots g p).push q (beta (S n)))
    (image T q C)
  rw [fixedNext]
  have up := T.act_ge (le_of_lt old.1) q
  exact (successor (J := J) ⟨low,old.2.mono up up⟩ ⟨low,next.2.mono up up⟩).mpr (.inl yes)

#print axioms Ahead.carried
#print axioms memberOmega
#print axioms successor
#print axioms predecessorDenied
end LTF.RULES.MatrixSuccessorData
