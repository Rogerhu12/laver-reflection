import LTF.DESCENT.TrialMap

/-! Reindex a trial assignment without changing the time, row or
column. The image of a persistent test is persistent: the missing
components of an assignment can be carried through a whole interval.
This lets us use the command rejection rule with a new assignment,
while retaining all earlier tests of the original assignment. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}

abbrev Scene (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Point L (Env.slots p d)

noncomputable abbrev frame (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Point.frame L (Env.slots p d)

variable {w z : Scene L p d}

theorem samePoint (hc : w.col = z.col) (ht : w.time = z.time) (ha : w.arg = z.arg) :
    w = z := by
  cases w
  cases z
  cases hc
  cases ht
  cases ha
  rfl

noncomputable def atEnv (e : M) (w : Scene L p d) : Scene L p d :=
  ⟨w.col,w.time,project d b e w.arg,w.bound,w.src,w.front,projectGood e w.valid⟩

theorem atStep (e : M) (step : Point.Step n w z) : Point.Step n (atEnv e w) (atEnv e z) :=
  ⟨step.1,congrArg (project d b e) step.2.1,step.2.2⟩

theorem atMove (e : M) (move : Point.Move w z) : Point.Move (atEnv e w) (atEnv e z) := by
  obtain ⟨j,r,c,a⟩ := move
  refine ⟨j,r,c,?_⟩
  change project d b e z.arg = Env.act p d j (project d b e w.arg)
  rw [a]
  exact projectPush p d e _ j

theorem liftStep (step : Point.Step n (atEnv e w) z) :
    ∃ y, Point.Step n w y ∧ atEnv e y = z := by
  have le : LTF.A.Model.le (w.col (num 0)) (z.col (num 0)) := by
    rcases zero_le n with pos|eq
    · exact le_of_lt ((Point.forward step pos).before (zero_le _) (zero_le _))
    rw [← eq] at step
    exact Or.inr (congrFun (Point.same step) (num 0))
  have good := (Env.slots p d).extend w.valid le (z.front.bound (zero_le _))
  let y : Scene L p d := ⟨z.col,z.time,w.arg,z.bound,z.src,z.front,good⟩
  exact ⟨y,⟨step.1,rfl,step.2.2⟩,samePoint (w := atEnv e y) (z := z) rfl rfl step.2.1.symm⟩

theorem liftMove (move : Point.Move (atEnv e w) z) :
    ∃ y, Point.Move w y ∧ atEnv e y = z := by
  obtain ⟨j,r,c,a⟩ := move
  change z.col = image T j w.col at c
  have lim : lt (T.action j (w.col (num 0))) s := by
    change lt (image T j w.col (num 0)) s
    rw [← c]
    exact z.front.bound (zero_le _)
  have good := (Env.slots p d).valid w.valid r lim
  rw [show T.action j (w.col (num 0)) = z.col (num 0) from congrFun c.symm _] at good
  let y : Scene L p d :=
    ⟨z.col,z.time,(Env.slots p d).push j w.arg,z.bound,z.src,z.front,good⟩
  exact ⟨y,⟨j,r,c,rfl⟩,
    samePoint (w := atEnv e y) (z := z) rfl rfl ((projectPush p d e w.arg j).trans a.symm)⟩

noncomputable def pull (e : M) (A : Test (frame L p d)) : Test (frame L p d) where
  holds w := A (atEnv e w)
  stable g := A.stable (atStep e g)
  cov g := A.cov (atMove e g)

noncomputable def imageTest (e : M) (A : Test (frame L p d)) : Test (frame L p d) where
  holds z := ∃ w, A w ∧ atEnv e w = z
  stable := by
    rintro m w z step ⟨y,h,rfl⟩
    obtain ⟨u,r,t⟩ := liftStep step
    exact ⟨u,A.stable r h,t⟩
  cov := by
    rintro w z move ⟨y,h,rfl⟩
    obtain ⟨u,r,t⟩ := liftMove move
    exact ⟨u,A.cov r h,t⟩

theorem rejectAt (e : M) {A B : Test (frame L p d)} (f : Reject A B) :
    Reject (pull e A) (pull e B) := by
  refine ⟨fun {x} => f.clash (w := atEnv e x),?_⟩
  intro Q n cl w z path ok
  apply f.abstracted (P := imageTest e Q) (n := n) _ (atStep e path) ⟨w,ok,rfl⟩
  rintro a b step ⟨⟨u,h,rfl⟩,pos⟩
  obtain ⟨v,r,_⟩ := liftStep step
  exact cl r ⟨h,pos⟩

theorem readsAt (w : Scene L p d) (low : lt i d) (f : Fits e d) (g : Lookup e i j) :
    Env.At d b (atEnv e w).arg i x ↔ Env.At d b w.arg j x :=
  fromName low f g

theorem atOff (f : Fits e d) (ne : ∀ j, lt j d → ∀ y, Lookup e j y → y ≠ i)
    (c : (Env.edit p d).under i w z) : atEnv e w = atEnv e z := by
  apply samePoint (w := atEnv e w) (z := atEnv e z) c.2.1 c.1
  apply (projectGood e w.valid).agree (projectGood e z.valid)
  intro j x q
  obtain ⟨y,r⟩ := existsLookup e j
  exact (fromName q.1 f r).mpr ((c.2.2 _ (ne j q.1 y r) _).mp ((fromName q.1 f r).mp q))

theorem changed (w : Scene L p d) (a : Fits e d) (l : lt x d) (f' : Change e i x f) :
    (Env.edit p d).under i (atEnv e w) (atEnv f w) := by
  refine ⟨rfl,rfl,?_⟩
  intro j ne z
  by_cases low : lt j d
  · obtain ⟨y,r⟩ := existsLookup e j
    exact (readsAt w low a r).trans
      (readsAt w low (a.change l f') (f'.2 j ne y r)).symm
  exact ⟨fun h => (low h.1).elim,fun h => (low h.1).elim⟩

#print axioms rejectAt
#print axioms changed
end LTF.DESCENT.Trial
