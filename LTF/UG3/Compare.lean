import LTF.UG3.Closed
import LTF.UG3.ReadTests

/-! The elementarity clause and two actual rank models give three
simultaneous consequences at the named entries of the comparison map. -/
namespace LTF.UG3.Relative
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open RankRule (sub)
open RankImage (power)
open Rectangle (restrictedTo)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def consequences (s t v x y z : Nat) :=
  conj (imp (restrictedTo s t v) (restrictedTo x y z))
    (conj (imp (power s t) (power x y)) (iff (sub s t) (sub x y)))

private def facts (r s t v : Nat) := conj (model r) (points r s t v)
private def relativeFacts (r s t v : Nat) :=
  conj (iff (restrictedTo s t v) (restricted r s t v))
    (conj (iff (power s t) (subsets r s t)) (iff (sub s t) (included r s t)))

private def complete : Tree (all 80 (all 81 (all 82 (all 83 (imp (facts 80 81 82 83)
    (relativeFacts 80 81 82 83)))))) := by
  let Γ := [facts 80 81 82 83]
  have h : Seq Γ (facts 80 81 82 83) := Seq.top
  have x := (Seq.mp.liftTree restrictTest).spec.spec.spec.spec.mp (Seq.pair h.first.first h.second)
  have a := (Seq.mp.liftTree powerTest).spec.spec.spec.mp h.first.first
  have b := (Seq.mp.liftTree subTest).spec.spec.spec.mp h.first.first
  have m := Seq.pair x (Seq.pair (a.mp (Seq.pair h.first.second h.second.first))
    (b.mp h.second.first))
  exact .generalize 80 (.generalize 81 (.generalize 82 (.generalize 83 m.intro.proof)))

private def pairFacts := conj (facts 3 31 32 33) (facts 4 41 42 43)
private def both : Rule pairFacts (imp localTests (consequences 31 32 33 41 42 43)) := by
  let Γ := [localTests,pairFacts]
  have h : Seq Γ pairFacts := Seq.top.weak
  have t : Seq Γ localTests := Seq.top
  have a : Seq Γ (imp (facts 3 31 32 33) (relativeFacts 3 31 32 33)) :=
    ((((Seq.mp.liftTree complete).inst 3 (by decide)).inst 31 (by decide)).inst 32
      (by decide)).inst 33 (by decide)
  have b : Seq Γ (imp (facts 4 41 42 43) (relativeFacts 4 41 42 43)) :=
    ((((Seq.mp.liftTree complete).inst 4 (by decide)).inst 41 (by decide)).inst 42
      (by decide)).inst 43 (by decide)
  have x := a.mp h.first
  have y := b.mp h.second
  have v := Seq.intro (y.first.second.weak.mp (t.first.weak.mp (x.first.first.weak.mp Seq.top)))
  have p := Seq.intro (y.second.first.second.weak.mp
    (t.second.first.weak.mp (x.second.first.first.weak.mp Seq.top)))
  have m := Seq.intro (y.second.second.second.weak.mp
    (t.second.second.first.weak.mp (x.second.second.first.weak.mp Seq.top)))
  have n := Seq.intro (x.second.second.second.weak.mp
    (t.second.second.second.weak.mp (y.second.second.first.weak.mp Seq.top)))
  exact (Seq.pair v (Seq.pair p (Seq.pair m n))).intro.intro.proof

def locations : Rule OpenB.elementary (all 60 (all 61
    (imp (query 5 60 61) (conj (mem 60 3) (mem 61 4))))) := by
  let Γ := [query 5 60 61,OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak
  have d := ((Seq.mp.liftTree AtomicClause.derive).mp h).first
  have a : Seq Γ (imp (maps 5 3 4) (imp (query 5 60 61) (mem 60 3))) :=
    (((((Seq.mp.liftTree (.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
      (.generalize 34 Tuple.domain)))))).inst 5 (by decide)).inst 60 (by decide)).inst 61
      (by decide)).inst 3 (by decide)).inst 4 (by decide)
  have b : Seq Γ (imp (query 5 60 61) (mem 61 4)) :=
    (d.second.inst 60 (by decide)).inst 61 (by decide)
  have u := Seq.pair ((a.mp d).mp Seq.top) (b.mp Seq.top)
  exact (Seq.gen 60 (Seq.gen 61 u.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

def compareAt (j r w : Nat) := imp (conj (model r) (model w))
  (all 31 (all 32 (all 33 (all 41 (all 42 (all 43
    (imp (entries j 31 32 33 41 42 43) (consequences 31 32 33 41 42 43))))))))

def compareModels : Rule OpenB.elementary (compareAt 5 3 4) := by
  let Γ := [entries 5 31 32 33 41 42 43,conj (model 3) (model 4),OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak.weak
  have b : Seq Γ (conj (model 3) (model 4)) := Seq.top.weak
  have t : Seq Γ (entries 5 31 32 33 41 42 43) := Seq.top
  have r := (Seq.mp.liftTree locations).mp h
  have x31 : Seq Γ (imp (query 5 31 41) (conj (mem 31 3) (mem 41 4))) :=
    (r.inst 31 (by decide)).inst 41 (by decide)
  have x32 : Seq Γ (imp (query 5 32 42) (conj (mem 32 3) (mem 42 4))) :=
    (r.inst 32 (by decide)).inst 42 (by decide)
  have x33 : Seq Γ (imp (query 5 33 43) (conj (mem 33 3) (mem 43 4))) :=
    (r.inst 33 (by decide)).inst 43 (by decide)
  have a := x31.mp t.first
  have d := x32.mp t.second.first
  have e := x33.mp t.second.second
  have p := Seq.pair b.first (Seq.pair a.first (Seq.pair d.first e.first))
  have q := Seq.pair b.second (Seq.pair a.second (Seq.pair d.second e.second))
  have m := (Seq.mp.liftTree readTests).mp (Seq.pair h t)
  have z := ((Seq.mp.liftTree both).mp (Seq.pair p q)).mp m
  have g43 := Seq.gen 43 z.intro (fresh (by decide +kernel))
  have g42 := Seq.gen 42 g43 (fresh (by decide +kernel))
  have g41 := Seq.gen 41 g42 (fresh (by decide +kernel))
  have g33 := Seq.gen 33 g41 (fresh (by decide +kernel))
  have g32 := Seq.gen 32 g33 (fresh (by decide +kernel))
  have g31 := Seq.gen 31 g32 (fresh (by decide +kernel))
  exact g31.intro.intro.proof

end LTF.UG3.Relative
