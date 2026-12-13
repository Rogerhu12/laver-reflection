import LTF.B.FromTape.SlotAtoms
import LTF.B.FromTape.GuardAt
import LTF.B.FromTape.Under

/-! Eliminate the literal natural-number guard at names above 7.
The implementation formula quantifies over sets containing every empty
set and closed under every successor. Specializing those two clauses
gives closure in the target proof calculus itself. -/
namespace LTF.B.FromTape.Witness.InductiveGuard
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Source (equal member negS impS allS)
open Natural (localized)
open Change (strong diff)
open Translate.Graph (emptyZ succZ)
variable {M : Type} [Ops M] {x y t a b c r : M}

private def empty (x : M) := emptyZ x (num 7)
private def suc (x y : M) := succZ x y (num 7)
private def inside (x : M) := member x (num 3)
private def start (x : M) := impS (empty x) (inside x)
private def base : M := allS (num 4) (start (num 4))
private def finish (x y : M) := impS (suc x y) (inside y)
private def step (x : M) := impS (inside x) (allS (num 5) (finish x (num 5)))
private def closed : M := allS (num 4) (step (num 4))
private def goal (x : M) := impS base (impS closed (inside x))

variable [IsPA M]

private theorem distinct {i j : Nat} (h : i ≠ j) : (num i : M) ≠ num j :=
  fun e => h (num_inj.mp e)

private theorem low {i : Nat} (h : lt (num 7) t) (p : i < 7) : num i ≠ t :=
  diff (lt_trans (num_lt.mpr p) h)

private theorem keep (y : M) (h : a ≠ x) : Source.Change x y a a := .inr ⟨h,rfl⟩
private theorem hit (x y : M) : Source.Change x y x y := .inl ⟨rfl,rfl⟩

private theorem moveEmpty (g : Source.Change x y a b) (hx : num 7 ≠ x) (hy : num 7 ≠ y) :
    ChangeNames x y (empty a) (empty b) :=
  (ChangeNames.memF (keep y hx) g).neg.all hx (fun e => (hy e).elim)

private theorem moveSuc {d : M} (g : Source.Change x y a b) (h : Source.Change x y c d)
    (hx : num 7 ≠ x) (hy : num 7 ≠ y) : ChangeNames x y (suc a c) (suc b d) := by
  have k := keep y hx
  have p := ChangeNames.memF k h
  have q := (ChangeNames.memF k g).neg.imp (ChangeNames.eqF k g)
  exact ((p.imp q).conj (q.imp p)).all hx (fun e => (hy e).elim)

private theorem moveStart (g : Source.Change x y a b) (hx : num 7 ≠ x)
    (hy : num 7 ≠ y) (h₃ : num 3 ≠ x) : ChangeNames x y (start a) (start b) :=
  (moveEmpty g hx hy).imp (ChangeNames.memF g (keep y h₃))

private theorem moveStep (g : Source.Change x y a b) (hx : num 7 ≠ x)
    (hy : num 7 ≠ y) (h₃ : num 3 ≠ x) (h₅ : num 5 ≠ x) (e₅ : num 5 ≠ y) :
    ChangeNames x y (step a) (step b) := by
  have s := (moveSuc g (keep y h₅) hx hy).imp (ChangeNames.memF (keep y h₅) (keep y h₃))
  exact (ChangeNames.memF g (keep y h₃)).imp (s.all h₅ (fun e => (e₅ e).elim))

theorem strongChange {i : Nat} (hi : i < 3) (h : lt (num 7) t)
    (g : Source.Change (num i) t x y) : ChangeNames (num i) t (strong x) (strong y) := by
  have p : (num 3 : M) ≠ num i := distinct (by omega)
  have q : (num 4 : M) ≠ num i := distinct (by omega)
  have u : (num 5 : M) ≠ num i := distinct (by omega)
  have v : (num 7 : M) ≠ num i := distinct (by omega)
  have z := (moveStart (keep t q) v (diff h) p).all q (fun e => (low h (by decide : 4 < 7) e).elim)
  have s := (moveStep (keep t q) v (diff h) p u (low h (by decide : 5 < 7))).all q
    (fun e => (low h (by decide : 4 < 7) e).elim)
  exact (z.imp (s.imp (ChangeNames.memF g (keep t p)))).all p
    (fun e => (low h (by decide : 3 < 7) e).elim)

private theorem wEmpty (x : M) : Formed (empty x) :=
  Syntax.all _ (Syntax.neg (Syntax.memF _ _))
private theorem wSuc (x y : M) : Formed (suc x y) :=
  Syntax.all _ (Syntax.equiv (Syntax.memF _ _)
    (Syntax.imp (Syntax.neg (Syntax.memF _ _)) (Syntax.eqF _ _)))
private theorem wInside (x : M) : Formed (inside x) := Syntax.memF _ _
private theorem wStart (x : M) : Formed (start x) := Syntax.imp (wEmpty x) (wInside x)
private theorem wBase : Formed (base : M) := Syntax.all _ (wStart _)
private theorem wFinish (x y : M) : Formed (finish x y) := Syntax.imp (wSuc x y) (wInside y)
private theorem wStep (x : M) : Formed (step x) := Syntax.imp (wInside x) (Syntax.all _ (wFinish _ _))
private theorem wClosed : Formed (closed : M) := Syntax.all _ (wStep _)
private theorem wGoal (x : M) : Formed (goal x) := Syntax.imp wBase (Syntax.imp wClosed (wInside x))
theorem wStrong (x : M) : Formed (strong x) := Syntax.all (num 3) (wGoal x)

theorem strongAt (h : lt (num 7) t) : Pad.Both (strong t) (localized t) := by
  unfold localized
  rw [Change.strongCode]
  exact (strongChange (by decide : 0 < 3) h (hit (num 0) t)).localize (low h (by decide : 0 < 7)) (wStrong _) (wStrong _)

/-- Each premise used when generalizing over the inductive set
is independent of the set variable. -/
private theorem clearEmpty (h : lt (num 7) t) : FreshFor (num 3) (empty t) := by
  have e : (num 7 : M) ≠ num 3 := distinct (by decide)
  have k : Change.Name (num 3) (num 3) t t := Change.Name.keep (low h (by decide : 3 < 7)).symm
  exact (Change.Shift.all e e (Change.Shift.mem (Change.Name.keep e) k).neg).fresh

private theorem clearSuc (hx : lt (num 7) x) (hy : lt (num 7) y) :
    FreshFor (num 3) (suc x y) := by
  have e : (num 7 : M) ≠ num 3 := distinct (by decide)
  have n : Change.Name (num 3) (num 3) (num 7) (num 7) := Change.Name.keep e
  have p : Change.Name (num 3) (num 3) x x := Change.Name.keep (low hx (by decide : 3 < 7)).symm
  have q : Change.Name (num 3) (num 3) y y := Change.Name.keep (low hy (by decide : 3 < 7)).symm
  have g := (Change.Shift.mem n q).equiv ((Change.Shift.mem n p).disj (Change.Shift.eqF n p))
  exact (Change.Shift.all e e g).fresh

private theorem use {Γ : List M} (h : Implies a b) (p : Local Γ a) : Local Γ b :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) p

private theorem startAt (ht : lt (num 7) t) : Implies base (start t) :=
  (moveStart (hit (num 4) t) (distinct (by decide)) (diff ht)
    (distinct (by decide))).rename.specialize (wStart _) (wStart _)

private theorem stepAt (ht : lt (num 7) t) : Implies closed (step t) :=
  (moveStep (hit (num 4) t) (distinct (by decide)) (diff ht)
    (distinct (by decide)) (distinct (by decide)) (low ht (by decide : 5 < 7))).rename.specialize
    (wStep _) (wStep _)

private theorem finishAt (hx : lt (num 7) x) (hy : lt (num 7) y) :
    Implies (allS (num 5) (finish x (num 5))) (finish x y) := by
  have n : (num 3 : M) ≠ num 5 := distinct (by decide)
  have e : (num 7 : M) ≠ num 5 := distinct (by decide)
  have p := moveSuc (keep y (low hx (by decide : 5 < 7)).symm) (hit (num 5) y) e (diff hy)
  exact (p.imp (ChangeNames.memF (hit (num 5) y) (keep y n))).rename.specialize
    (wFinish _ _) (wFinish _ _)

private theorem emptyStrong (ht : lt (num 7) t) : Implies (empty t) (strong t) := by
  have e := wEmpty t
  have p : Local [closed,base,empty t] (inside t) :=
    .mp (use (startAt ht) (.weak _ (.hyp wBase))) (.weak _ (.weak _ (.hyp e)))
  have g : Implies (empty t) (goal t) :=
    ⟨e,wGoal t,(Local.discharge e (Local.discharge wBase (Local.discharge wClosed p))).closed⟩
  exact g.bindAfter (clearEmpty ht)

private theorem advance (hx : lt (num 7) x) (hy : lt (num 7) y) :
    Under (strong x) (suc x y) (strong y) := by
  have f := wStrong x
  have s := wSuc x y
  let Γ := [closed,base,suc x y,strong x]
  have a : Local Γ base := .weak _ (.hyp wBase)
  have b : Local Γ closed := .hyp wClosed
  have m : Local Γ (strong x) := .weak _ (.weak _ (.weak _ (.hyp f)))
  have n : Local Γ (suc x y) := .weak _ (.weak _ (.hyp s))
  have v : Implies (strong x) (goal x) := Implies.spec (num 3) (wGoal x)
  have i : Local Γ (inside x) := .mp (.mp (use v m) a) b
  have u := use (finishAt hx hy) (Local.mp (use (stepAt hx) b) i)
  have p := Local.mp u n
  have g : Under (strong x) (suc x y) (goal y) :=
    ⟨f,Syntax.imp s (wGoal y),(Local.discharge f (Local.discharge s
      (Local.discharge wBase (Local.discharge wClosed p)))).closed⟩
  exact g.bind (Bound.free _ _) (clearSuc hx hy)

theorem zero (ht : lt (num 7) t) (hr : r ≠ t) : Implies (emptyZ t r) (localized t) :=
  ((Slots.emptyAlpha hr (diff ht)).1.trans (emptyStrong ht)).trans (strongAt ht).1

theorem successor (hx : lt (num 7) x) (hy : lt (num 7) y) (rx : r ≠ x) (ry : r ≠ y) :
    Under (localized x) (succZ x y r) (localized y) :=
  (strongAt hx).2.trans ((advance hx hy).trim
    (Slots.succAlpha rx ry (diff hx) (diff hy)).1 (strongAt hy).1)

#check zero
#print axioms zero
#check successor
#print axioms successor
end LTF.B.FromTape.Witness.InductiveGuard
