import LTF.F.Stages

/-! Unroll an existential block by object induction. A state consists
of the number of binders still to open and the list of names already
chosen. All other variables, including the trial, stay in the context. -/
namespace LTF.F.Internal.Chase
open Laver.Arith
open Triple.Component
variable {n : Nat} {Γ : Context n}

/-- Slots x,v,e,k under the binder. The next list v extends e by one
name x which must pass the bottom-domain test. -/
def child (domain : Form (n+4)) : Form (n+3) :=
  .ex (.and (.eq (.var 1) (cons (.var 0) (.var 2))) domain)

def joint (block path : Form (n+2)) : Form (n+1) :=
  .ex (.and block path)

def parentAt (p : Form (n+2)) := p.sub (succSub n).up
def childAt (p : Form (n+2)) := p.sub (Sub.shift (n+1)).up

/-- One local semantic implication for a remaining existential.
The extension list is quantified before any comparison of codes. -/
def splitAt (block : Form (n+2)) (domain : Form (n+4)) : Form n :=
  .all (.all (.imp (parentAt block) (.ex (.and (child domain) (childAt block)))))

/-- The path test need only retain the first successful child,
even if several witnesses work. It has no terminal matrix clause. -/
def keep (block path : Form (n+2)) (domain : Form (n+4)) : Form n :=
  .all (.all (.imp (parentAt path)
    (.all (.imp (Code.first (.and (child domain) (childAt block))) (childAt path)))))

theorem step (A : OrderRules) (block path : Form (n+2)) (domain : Form (n+4))
    (openOne : Proof Γ (splitAt block domain))
    (retain : Proof Γ (keep block path domain)) :
    Proof Γ (.all (.imp ((joint block path).sub (succSub n)) (joint block path))) := by
  let pair := Form.and (parentAt block) (parentAt path)
  let goal := Form.and (child domain) (childAt block)
  let Δ := raiseCtx (raiseCtx Γ)
  have choose : Proof (pair :: Δ) (.ex (Code.first goal)) :=
    (Code.minimum A goal).mp ((openOne.fresh.fresh.more pair).mp (Proof.here pair Δ).fst)
  have carry : Proof (pair :: Δ) (.all (.imp (Code.first goal) (childAt path))) :=
    (retain.fresh.fresh.more pair).mp (Proof.here pair Δ).snd
  have both : Proof (pair :: Δ) (.ex (.and (childAt block) (childAt path))) := by
    refine (Payload.mapEx (a := Code.first goal) (.gen (.intro ?_))).mp choose
    have one := Proof.here (Code.first goal) (raiseCtx (pair :: Δ))
    exact .pair one.fst.snd ((carry.fresh.more _).mp one)
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE (Proof.here ((joint block path).sub (succSub n)) (raiseCtx Γ))
  apply both.weak
  intro p hp
  rcases List.mem_cons.mp hp with eq | old
  · exact List.mem_cons.mpr (.inl eq)
  · exact .tail _ (.tail _ old)

theorem stable (q : Form n) : q.lift.sub (succSub n) = q.lift := by
  unfold Form.lift
  rw [Trace.twice] <;> rfl

theorem fixed (q : Form n) (a : Term n) : q.lift.inst a = q := by
  unfold Form.lift Form.inst
  rw [Trace.twice]
  exact Code.identity q

theorem descend (p : Form (n+1)) (a : Term n)
    (one : Proof Γ (.all (.imp (p.sub (succSub n)) p))) :
    Proof Γ (.imp (p.inst a) (p.inst (.num 0))) := by
  let q := p.inst (.num 0)
  let inv := Form.imp p q.lift
  have z : Proof Γ (inv.inst (.num 0)) := by
    change Proof Γ (.imp q (q.lift.inst (.num 0)))
    rw [fixed]
    exact .intro (.here _ _)
  have s : Proof Γ (.all (.imp inv (inv.sub (succSub n)))) := by
    apply Proof.gen
    apply Proof.intro
    change Proof (inv :: raiseCtx Γ) (.imp (p.sub (succSub n)) (q.lift.sub (succSub n)))
    rw [stable]
    exact (one.fresh.more inv).chain (.here _ _)
  have h := (((Proof.base (.induction inv)).mp z).mp s).spec a
  change Proof Γ (.imp (p.inst a) (q.lift.inst a)) at h
  rw [fixed] at h
  exact h

/-- One common terminal assignment. The zero case needs no fresh name. -/
theorem terminal (A : OrderRules) (block path : Form (n+2)) (domain : Form (n+4))
    (openOne : Proof Γ (splitAt block domain))
    (retain : Proof Γ (keep block path domain)) (t : Term n)
    (top : Proof Γ ((joint block path).inst t)) :
    Proof Γ ((joint block path).inst (.num 0)) :=
  (descend _ t (step A block path domain openOne retain)).mp top

#check terminal
#print axioms step
#print axioms descend
#print axioms terminal
end LTF.F.Internal.Chase
