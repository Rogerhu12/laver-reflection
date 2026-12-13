import LTF.C.Reduction

/-! Every right power acts on its own successor test just as the
generator does. The backward recurrence suffices. No functionality
of the right-power graph is required. -/
namespace LTF.C.Hilbert.Squares
open Formula
open Descent (edge)
open Stage (g mul elt)
open Right (P L)
open Statement (inductiveAtZero)

def law (x z : Nat) := imp (mul g x z) (mul x x z)
def test (i : Nat) := all 15 (imp (edge P i 15) (all 16 (law 15 16)))
def rules := conj (elt g) (conj Stage.ld (conj Stage.origin (conj Stage.row Right.powers)))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def initial : Seq [rules] (Induction.base (test 0)) := by
  change Seq [rules] (all 4 (imp (vacuous 4) (test 4)))
  have d : Seq [rules] rules := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [mul g 15 16,edge P 4 15,vacuous 4,rules]
  have e : Seq Γ (eq 15 g) :=
    ((d.second.second.first.spec.weak.mp Seq.top).second.second.spec.weak.mp Seq.top).weak
  have r : Seq Γ (mul g 15 16) := Seq.top
  have z : Seq Γ (mul g g 16) := eqMove e r (by decide)
  apply Seq.raa z.weak
  have n : Seq (neg (mul 15 15 16)::Γ) (neg (mul 15 15 16)) := Seq.top
  exact eqMove e.weak n (by decide)

private def ctx := [Right.prevPower,edge P 5 15,succAt 4 5,test 4,rules]

private def lift : Seq ctx (all 16 (law 15 16)) := by
  have r : Seq ctx rules := Seq.top.weak.weak.weak.weak
  have a : Seq ctx Right.prevPower := Seq.top
  have t : Seq ctx (test 4) := Seq.top.weak.weak.weak
  have old : Seq ctx (imp (edge P 4 13) (all 16 (law 13 16))) :=
    t.inst 13 (by decide)
  have act : Seq ctx (imp (edge L 13 15) (conj (elt 13) (mul g 13 15))) :=
    (r.second.second.second.first.inst 13 (by decide)).inst 15 (by decide)
  have p := act.mp a.second
  have same : Seq ctx (law 13 15) := (old.mp a.first).inst 15 (by decide)
  have y := same.mp p.second
  let tri := conj (mul g 13 15) (conj (mul g 13 15) (mul 13 13 15))
  have f : Seq ctx (imp (conj (elt g) (conj (elt 13) (elt 13)))
      (all 44 (all 45 (all 46 (imp (conj (mul g 13 44)
        (conj (mul g 13 45) (mul 13 13 46)))
        (all 47 (imp (mul g 46 47) (mul 44 45 47)))))))) :=
    ((r.second.first.inst g (by decide)).inst 13 (by decide)).inst 13 (by decide)
  have h := f.mp (Seq.pair r.first (Seq.pair p.first p.first))
  have g' : Seq ctx (imp tri (all 47 (law 15 47))) :=
    ((h.inst 15 (by decide)).inst 15 (by decide)).inst 15 (by decide)
  have step := g'.mp (Seq.pair p.second (Seq.pair p.second y))
  exact Seq.gen 16 (step.inst 16 (by decide)) (fresh (by decide))

private def advance : Seq [rules] (Induction.step (test 0)) := by
  change Seq [rules] (all 4 (imp (test 4) (all 5 (imp (succAt 4 5) (test 5)))))
  have d : Seq [rules] rules := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  have next := d.second.second.second.second.spec.spec
  have h : Seq [edge P 5 15,succAt 4 5,test 4,rules] (ex 13 Right.prevPower) :=
    (next.weak.weak.mp Seq.top).spec.weak.mp Seq.top
  exact Seq.obtainEx h lift (fresh (by decide)) (by decide)

def formula := Induction.result (test 0)

def derive : Tree (imp rules formula) := by
  have i := Induction.proof (test 0)
    ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree i).mp initial).mp advance).intro.proof

def fromAlgebra : Tree (imp Reduction.data formula) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  have a := d.second.first
  have t := d.second.second.second.first
  have r : Seq [Reduction.data] rules :=
    Seq.pair a.first.second (Seq.pair a.second.second.second
      (Seq.pair t.first.second.second (Seq.pair t.first.second.first t.second.second.second)))
  exact ((Seq.mp.liftTree derive).mp r).intro.proof

end LTF.C.Hilbert.Squares
