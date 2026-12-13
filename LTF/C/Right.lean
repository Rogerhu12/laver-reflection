import LTF.C.Induction
import LTF.C.DescentProof

/-! Internal right powers. The graph U is restricted to the part of the
critical sequence strictly below the cut. A power is read by its entry in
P, starting at index zero. Every quantifier, including the induction index,
lives in the object language. -/
namespace LTF.C.Hilbert.Right
open Formula
open Descent (edge I)

def γ := 27
def U := 51
def P := 52
def F := 53
def L := 54

def earlier (x a : Nat) := all 17 (imp (mem 17 a) (neg (edge x 17 17)))
def critical (x a : Nat) :=
  conj (mem a γ) (conj (edge x a a) (earlier x a))
def live (x a : Nat) := conj (critical x a) (neg (eq x I))
def diagonalFree := all 16 (imp (mem 16 γ) (neg (edge I 16 16)))
def entries (i x a : Nat) := conj (edge P i x) (edge U i a)

def invariant (i : Nat) :=
  all 15 (all 16 (imp (entries i 15 16) (live 15 16)))
def p := invariant 0

def start := all 4 (imp (vacuous 4)
  (all 15 (all 16 (imp (entries 4 15 16) (critical 15 16)))))
def below := all 5 (all 16 (imp (edge U 5 16) (mem 16 γ)))
def prevPower := conj (edge P 4 13) (edge L 13 15)
def prevPoint := conj (edge U 4 14) (edge F 14 16)
def powers := all 4 (all 5 (imp (succAt 4 5)
  (all 15 (imp (edge P 5 15) (ex 13 prevPower)))))
def points := all 4 (all 5 (imp (succAt 4 5)
  (all 16 (imp (edge U 5 16) (ex 14 prevPoint)))))

/-- Visible image of one diagonal cell, and transport of an initial
segment disjoint from the diagonal. L is left multiplication by the
generator. F acts on ordinal arguments. -/
def linked := conj (edge L 13 15) (conj (edge F 14 16) (mem 16 γ))
def onImages (q : Formula) := all 13 (all 14 (all 15 (all 16 (imp linked q))))
def carries := onImages (imp (edge 13 14 14) (edge 15 16 16))
def skips := onImages (imp (earlier 13 14) (earlier 15 16))

def laws := conj diagonalFree (conj start (conj below
  (conj powers (conj points (conj carries skips)))))
def statement := closed (imp laws (Induction.result p))

private theorem fresh {n : Nat} {Γ : List Formula}
    (b : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp b r hr

private def apart {Γ : List Formula} (unit : Seq Γ diagonalFree)
    (c : Seq Γ (critical 15 16)) : Seq Γ (live 15 16) := by
  apply Seq.pair c
  have n := unit.spec.mp c.first
  apply Seq.deny _ n.weak
  have e : Seq (eq 15 I::Γ) (eq 15 I) := Seq.top
  exact eqMove e c.second.first.weak (by decide)

private def initial : Seq [laws] (Induction.base p) := by
  have h : Seq [laws] laws := Seq.top
  change Seq [laws] (all 4 (imp (vacuous 4) (invariant 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  exact apart h.first.weak.weak
    ((h.second.first.spec.weak.mp Seq.top).spec.spec.weak.mp Seq.top)

private def ctx := [entries 5 15 16,succAt 4 5,invariant 4,laws]

private def propagate : Seq (prevPoint::prevPower::ctx) (live 15 16) := by
  let Δ := prevPoint::prevPower::ctx
  have a : Seq Δ prevPoint := Seq.top
  have b : Seq Δ prevPower := Seq.top.weak
  have d : Seq Δ (entries 5 15 16) := Seq.top.weak.weak
  have t : Seq Δ (invariant 4) := Seq.top.weak.weak.weak.weak
  have h : Seq Δ laws := Seq.top.weak.weak.weak.weak.weak
  have j : Seq Δ (imp (entries 4 13 14) (live 13 14)) :=
    (t.inst 13 (by decide)).inst 14 (by decide)
  have old := (j.mp (Seq.pair b.first a.first)).first
  have lt := h.second.second.first.spec.spec.mp d.second
  have m : Seq Δ linked := Seq.pair b.second (Seq.pair a.second lt)
  have ops := h.second.second.second.second.second
  have hit := (ops.first.spec.spec.spec.spec.mp m).mp old.second.first
  have miss := (ops.second.spec.spec.spec.spec.mp m).mp old.second.second
  exact apart h.first (Seq.pair lt (Seq.pair hit miss))

private def advance : Seq [laws] (Induction.step p) := by
  change Seq [laws] (all 4 (imp (invariant 4) (all 5 (imp (succAt 4 5) (invariant 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  have h : Seq ctx laws := Seq.top.weak.weak.weak
  have i : Seq ctx (succAt 4 5) := Seq.top.weak
  have d : Seq ctx (entries 5 15 16) := Seq.top
  have r := h.second.second.second
  have x := (r.first.spec.spec.mp i).spec.mp d.first
  have y := (r.second.first.spec.spec.mp i).spec.mp d.second
  apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
  exact Seq.obtainEx y.weak propagate (fresh (by decide)) (by decide)

theorem slots : Induction.Slots p :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

def survive : Tree (imp laws (Induction.result p)) := by
  have d : Seq [laws] (Induction.principle p) :=
    Seq.mp.liftTree (Induction.proof p slots)
  exact ((d.mp initial).mp advance).intro.proof

def rightSurvives : Tree statement := Tree.bindAll survive

end LTF.C.Hilbert.Right
