import LTF.F.Selection

/-! A stage may have many realizations. Stabilization speaks of one
group j at a time and is universal in the realization at a later stage.
All of these are formulas of the outer arithmetic calculus. -/
namespace LTF.F.Internal.Stages
open Laver.Arith
variable {n : Nat} {Γ : Context n}

theorem casesPA {p q : Form n} (yes : Proof Γ (.imp p q))
    (no : Proof Γ (.imp (.neg p) q)) : Proof Γ q := by
  apply Proof.reductio (q := q)
  · refine (no.more _).mp ?_
    exact .negI (((yes.more _).more _).mp (.here _ _))
      ((Proof.here (.neg q) Γ).more _)
  · exact .here _ _

theorem select (A : OrderRules) (p : Form (n+1)) (q : Form n)
    (yes : Proof Γ (.all (.imp (Code.first p) q.lift)))
    (no : Proof Γ (.imp (.neg (.ex p)) q)) : Proof Γ q := by
  have one : Proof Γ (.ex (Selection.item p)) :=
    (Code.minimum A (Selection.candidate p)).mp (Selection.total p)
  apply Proof.exE one
  let t := Selection.item p
  let e := (Form.ex p).lift
  have chosen := Proof.here t (raiseCtx Γ)
  refine casesPA (p := e) (.intro ?_) ?_
  · exact ((yes.fresh.more t).more e).mp
      (Selection.success p (chosen.more e) (.here _ _))
  · exact (Triple.Component.up no).more t

/-- The antecedent has slots z,u,r,k,i,d,a,b. The consequent has slots
j,z,u,r,i,d,a,b. At the implication the slots are z,u,r,j,k,i,d,a,b. -/
def source : Sub 8 9 := fun i =>
  .var ⟨if i.val < 3 then i.val else i.val + 1, by split <;> omega⟩

def target : Sub 8 9 := fun i =>
  .var ⟨if i.val = 0 then 3 else if i.val < 4 then i.val - 1 else i.val + 1, by
    split <;> try split
    all_goals omega⟩

def check (run test : Form 8) : Form 6 :=
  .all (.all (.all (.imp (run.sub source) (test.sub target))))

/-- At slots k,c,j,i,d,a,b, forget c and put j before k. -/
def stageAt : Sub 6 7 := fun i =>
  .var ⟨if i.val = 0 then 2 else if i.val = 1 then 0 else i.val + 1, by
    split <;> try split
    all_goals omega⟩

def stable (run test : Form 8) : Form 5 :=
  .ex (.all (.imp (.lt (.var 1) (.var 0)) ((check run test).sub stageAt)))

def guard : Form 5 := .lt (.var 0) (.var 1)
def search (p : Form 5) := p.sub (Sub.shift 3).up.up
def selected (p : Form 5) (run test : Form 8) : Form 3 :=
  .all (.all (.imp guard (.all (.imp (Code.first (search p)) (stable run test).lift))))

def missed (p : Form 5) (run test : Form 8) : Form 3 :=
  .all (.all (.imp guard (.imp (.neg (.ex (search p))) (stable run test))))

def points (run test : Form 8) : Form 3 :=
  .all (.all (.imp guard (stable run test)))

theorem every {Δ : Context 3} (A : OrderRules) (p : Form 5) (run test : Form 8)
    (yes : Proof Δ (selected p run test)) (no : Proof Δ (missed p run test)) :
    Proof Δ (points run test) :=
  .gen (.gen (.intro
    (select A (search p) (stable run test)
      ((yes.fresh.fresh.more guard).mp (.here _ _))
      ((no.fresh.fresh.more guard).mp (.here _ _)))))

def oldSlots : Sub 5 8 := fun i =>
  .var ⟨if i.val = 0 then 2 else i.val + 3, by split <;> omega⟩

/-- At any stage k and any requested length i, realize the stage
in a failing trial. There is no mention of the group tests here. -/
def live (D : Triple) (run : Form 8) : Form 3 :=
  .all (.all (.ex (.ex (.ex (.and
    ((Form.and D.trial (.neg D.hit)).sub oldSlots) run)))))

/-- Reset the realization after increasing the requested length.
The old witness need not extend to the new length. -/
theorem merge (B : Batch n) (allLengths : Proof Γ (.all (.ex B.cover))) :
    Proof Γ B.merge := by
  let goal := (Form.ex B.cover).sub (succSub n)
  have e : Proof (raiseCtx Γ) goal := by
    have h := (Triple.Component.up allLengths).spec (Laver.Arith.next (.var 0))
    change Proof _ (((Form.ex B.cover).sub (Sub.shift n).up).inst
      (Laver.Arith.next (.var 0))) at h
    rw [Form.inst, Trace.twice] at h
    have v : Trace.compose (Sub.shift n).up
        (Sub.plug (Laver.Arith.next (.var 0) : Term (n+1))) = succSub n := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [v] at h
    exact h
  exact .gen (.gen (.gen (.intro (.intro
    (((Triple.Component.up (Triple.Component.up e)).more _).more _)))))

#check every
#check merge
#print axioms select
#print axioms every
#print axioms merge
end LTF.F.Internal.Stages
