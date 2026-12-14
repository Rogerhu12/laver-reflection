import LTF.B.FromTape.IterateTotal

/-! Existence of a successor for every natural, followed by the
construction of the three witnesses required in each iterateZ step. -/
namespace LTF.B.FromTape.Iterate.Generate
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness.Index (sound)

private def weak := conj (ex 4 (conj (mem 4 6) (vacuous 4)))
  (all 4 (imp (mem 4 6) (ex 5 (conj (mem 5 6) (Formula.succAt 4 5)))))

private def infinity : Tree (ex 6 weak) :=
  Tree.mp (show Tree (imp FixedZF.infiniteForm (ex 6 weak)) from sound rfl)
    FixedZF.infinityProof

private def useInductive : Tree (imp Natural.original (all 6 (imp weak (mem 0 6)))) :=
  sound rfl

private def smaller : Tree (imp (nat 0) (ex 5 (Formula.succAt 0 5))) := by
  let Δ := [weak,nat 0]
  have w : Seq Δ weak := Seq.top
  have n : Seq Δ (nat 0) := Seq.top.weak
  have g := (Seq.mp.liftTree Natural.towardsOriginal).mp n
  have m := ((Seq.mp.liftTree useInductive).mp g).spec.mp w
  let cell := conj (mem 5 6) (Formula.succAt 0 5)
  have e : Seq Δ (ex 5 cell) := (w.second.inst 0 (by decide)).mp m
  have h : Seq (cell::Δ) cell := Seq.top
  have a := Seq.obtainEx e (Seq.witness 5 h.second) (fresh (by decide)) (by decide)
  exact (Seq.obtainEx (Seq.mp.liftTree infinity) a (fresh (by decide)) (by decide)).intro.proof

private def generated (i : Nat)
    (r : Tree (imp (ex 5 (Formula.succAt 0 5)) (ex i (Formula.succAt 0 i)))) :
    Tree (imp (nat 0) (ex i (Formula.succAt 0 i))) := by
  have h : Seq [nat 0] (ex 5 (Formula.succAt 0 5)) := (Seq.mp.liftTree smaller).mp Seq.top
  exact ((Seq.mp.liftTree r).mp h).intro.proof

def successorDomain : Tree (imp (nat 0) (ex 1 (Formula.succAt 0 1))) := generated 1 (sound rfl)

def next : Tree (imp (nat 8) (ex 17 (Formula.succAt 8 17))) :=
  specialize 0 8 (generated 17 (sound rfl)) (by decide)

def firstValue : Tree (imp (point 8) (ex 18 (query 8 18))) := by
  let b := conj (entryAt 11 8 10) (all 11 (imp (query 8 11) (eq 10 11)))
  have h : Seq [point 8] (ex 10 b) := Seq.top
  have c : Seq [b,point 8] b := Seq.top
  have e := Seq.obtainEx h (Seq.witness 10 c.first) (fresh (by decide)) (by decide)
  have a : Tree (imp (ex 10 (entryAt 11 8 10)) (ex 18 (query 8 18))) := sound rfl
  exact ((Seq.mp.liftTree a).mp e).intro.proof

def secondValue : Tree (imp (point 17) (ex 19 (query 17 19))) :=
  let u : Tree (imp (point 17) (ex 18 (query 17 18))) :=
    specialize 8 17 firstValue (by decide)
  Tree.mp (show Tree (imp (imp (point 17) (ex 18 (query 17 18)))
    (imp (point 17) (ex 19 (query 17 19)))) from sound rfl) u

def inDomain : Tree (imp (nat 0) (imp (Formula.succAt 0 1) (imp (mem 8 0)
    (imp (Formula.succAt 8 17) (conj (interval 8) (interval 17)))))) :=
  specialize 9 17 indices (by decide)

def recover : Tree (imp frame (imp addSteps (samples addition))) := by
  let Δ := [mem 8 0,addSteps,frame]
  have m : Seq Δ (mem 8 0) := Seq.top
  have s : Seq Δ addSteps := Seq.top.weak
  have h : Seq Δ frame := Seq.top.weak.weak
  have b : Seq Δ (Induction.result (below 0)) := Seq.mp.liftTree memberBound
  have n : Seq Δ (nat 8) := ((b.spec.mp h.first).spec.mp m).first
  have j := (Seq.mp.liftTree next).mp n
  have g : Seq (Formula.succAt 8 17::Δ) (Formula.succAt 8 17) := Seq.top
  have t := (((Seq.mp.liftTree inDomain).mp h.first).mp h.second.first).mp m
  have e := t.weak.mp g
  have l := (Seq.mp.liftTree firstValue).mp
    ((h.second.second.inst 8 (by decide)).weak.mp e.first)
  have r := (Seq.mp.liftTree secondValue).mp
    ((h.second.second.inst 17 (by decide)).weak.mp e.second)
  have step := ((s.spec.mp m).inst 17 (by decide)).weak.mp g
  let Γ := query 17 19::query 8 18::Formula.succAt 8 17::Δ
  have u : Seq Γ (query 8 18) := Seq.top.weak
  have v : Seq Γ (query 17 19) := Seq.top
  have firstQuery : Tree (imp (query 8 18) (entryAt 11 8 18)) := sound rfl
  have p := (step.inst 18 (by decide)).weak.weak.mp
    ((Seq.mp.liftTree firstQuery).mp u)
  have q : Seq Γ addition := (p.inst 19 (by decide)).mp v
  have a : Seq Γ (witnesses addition) :=
    Seq.witness 17 (Seq.witness 18 (Seq.witness 19
      (g.weak.weak.pair (u.pair (v.pair q)))))
  have z := Seq.obtainEx r.weak a (fresh (by decide)) (by decide)
  have w := Seq.obtainEx l z (fresh (by decide)) (by decide)
  have o := Seq.obtainEx j w (fresh (by decide)) (by decide)
  exact (Seq.gen 8 o.intro (fresh (by decide))).intro.intro.proof

#print axioms successorDomain
#print axioms recover

end LTF.B.FromTape.Iterate.Generate
