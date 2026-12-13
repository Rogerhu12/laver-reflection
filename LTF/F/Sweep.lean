import LTF.F.Chase

/-! PA recursion over a search history. The extension relation is
tested for realizability at every length before minimizing. With
no such extension the old condition survives the stage. -/
namespace LTF.F.Internal.Sweep
open Laver.Arith
open Chase
variable {n : Nat} {Γ : Context n}

/-- Using the variable which has just been bound to a selected code. -/
theorem itself (p : Form (n+1)) {Δ : Context (n+1)} (h : Proof Δ p) :
    Proof Δ (Form.ex p).lift := by
  change Proof Δ (.ex (skip p))
  apply Proof.exI (.var 0)
  unfold skip Form.inst
  rw [Trace.twice]
  have e : Trace.compose (Sub.shift n).up (Sub.plug (.var 0 : Term (n+1))) = Code.ids := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e,Code.identity]
  exact h

variable (history : Form (n+2)) (realized : Form (n+2)) (legal : Form (n+3))

/-- history(c,k), realized(i,c), legal(v,c,k). A condition c has
the very same realizability predicate at all stages k. -/
def good : Form (n+2) := .and history (skip (.all realized))
def candidate : Form (n+3) :=
  .and legal (childAt (parentAt (skip (.all realized))))
def advance : Form n :=
  .all (.all (.imp (good history realized)
    (.all (.imp (Code.first (candidate realized legal)) (childAt (parentAt history))))))
def defer : Form n :=
  .all (.all (.imp (good history realized)
    (.imp (.neg (.ex (candidate realized legal))) (parentAt history))))

theorem unchanged :
    parentAt (skip (.all realized)) = skip (.all realized) := by
  unfold parentAt skip
  rw [Trace.twice, Trace.composeUp] <;> rfl

theorem proceed (A : OrderRules) (add : Proof Γ (advance history realized legal))
    (miss : Proof Γ (defer history realized legal)) :
    Proof Γ (.all (.imp (.ex (good history realized))
      ((Form.ex (good history realized)).sub (succSub n)))) := by
  let g := good history realized
  let opt := candidate realized legal
  let Δ := raiseCtx (raiseCtx Γ)
  have old := Proof.here g Δ
  have promote : Proof (g :: Δ) (Form.ex (parentAt g)).lift := by
    refine Stages.select A opt _ ?_ (.intro ?_)
    · have nextCode := (add.fresh.fresh.more g).mp old
      apply Proof.gen
      apply Proof.intro
      have choice := Proof.here (Code.first opt) (raiseCtx (g :: Δ))
      apply itself (childAt (parentAt g))
      exact .pair ((nextCode.fresh.more _).mp choice) choice.fst.snd
    · have keep := (miss.fresh.fresh.more g).mp old
      have live : Proof (g :: Δ) (parentAt (skip (.all realized))) := by
        rw [unchanged]
        exact old.snd
      exact itself (parentAt g) (.pair ((keep.more _).mp (.here _ _)) (live.more _))
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE (Proof.here (.ex g) (raiseCtx Γ))
  apply promote.weak
  intro p hp
  rcases List.mem_cons.mp hp with eq | mem
  · exact List.mem_cons.mpr (.inl eq)
  · exact .tail _ (.tail _ mem)

theorem allStages (A : OrderRules)
    (init : Proof Γ ((Form.ex (good history realized)).inst (.num 0)))
    (add : Proof Γ (advance history realized legal))
    (miss : Proof Γ (defer history realized legal)) :
    Proof Γ (.all (.ex (good history realized))) :=
  ((Proof.base (.induction (.ex (good history realized)))).mp init).mp
    (proceed history realized legal A add miss)

/-- The unextended condition at c = 0 has no demands on u,z.
For a nonempty condition R tests the particular joint assignment. -/
def demands (R : Form 8) : Form 8 :=
  .imp (.neg (.eq (.var 4) (.num 0))) R

/-- At z,u,r,i,c,d,a,b extract the failed trial predicate r,i,d,a,b. -/
def coordinates : Sub 5 8 := fun i =>
  .var ⟨if i.val < 2 then i.val + 2 else i.val + 3, by split <;> omega⟩

def instances (D : Triple) (R : Form 8) : Form 5 :=
  .ex (.ex (.ex (.and
    ((Form.and D.trial (.neg D.hit)).sub coordinates) (demands R))))

/-- With the condition exposed, slots are c,z,u,r,k,i,d,a,b. -/
def state : Sub 5 9 := fun i =>
  .var ⟨if i.val = 0 then 0 else if i.val = 1 then 4 else i.val + 4, by
    split <;> try split
    all_goals omega⟩

def onTrial : Sub 8 9 := fun i =>
  .var ⟨if i.val = 4 then 0 else if i.val = 3 then 5 else i.val + 1, by
    split <;> try split
    all_goals omega⟩

def run (H : Form 5) (R : Form 8) : Form 8 :=
  .ex (.and (H.sub state) ((demands R).sub onTrial))

#check run
#check allStages
#print axioms proceed
#print axioms allStages
end LTF.F.Internal.Sweep
