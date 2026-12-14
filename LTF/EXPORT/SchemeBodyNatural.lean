import LTF.EXPORT.SchemeBodyCore
import LTF.C.Alpha
import LTF.C.Transport

/-! Pure Hilbert trees for the two natural-number guards. The Infinity
rearrangement is retained as a tree, with no implementation tape state. -/
namespace LTF.EXPORT.SchemeBody.Natural
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

private def infiniteForm := ex 0 (conj
  (ex 1 (conj (mem 1 0) (all 2 (neg (mem 2 1)))))
  (all 1 (imp (mem 1 0) (ex 2 (conj (mem 2 0)
    (all 3 (iff (mem 3 2) (imp (neg (mem 3 1)) (eq 3 1)))))))))

private def exchange {Γ : List Formula} {x : Nat} {a b : Formula}
    (h : Seq Γ (ex x (conj a b))) (fr : Fresh x Γ) : Seq Γ (ex x (conj b a)) := by
  have w : Seq (conj a b :: Γ) (conj a b) := Seq.top
  exact h.obtainEx (Seq.witness x (w.second.pair w.first)) fr
    (by simp [ex,occurs])

private def seed := all 7 (neg (mem 7 4))
private def inside := conj (ex 4 (conj seed (mem 4 6)))
  (all 4 (imp (mem 4 6) (ex 5 (conj (Formula.succAt 4 5) (mem 5 6)))))
private def swapped := conj (ex 4 (conj (mem 4 6) seed))
  (all 4 (imp (mem 4 6) (ex 5 (conj (mem 5 6) (Formula.succAt 4 5)))))

private theorem fresh4 : Fresh 4 [inside] := by
  intro p hp
  rw [List.mem_singleton.mp hp]
  decide

private theorem fresh5 : Fresh 5 [mem 4 6,inside] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · decide
  · rw [List.mem_singleton.mp hp]
    decide

private def rearrange : Tree (ex 6 swapped) := by
  have inf : Seq [] (ex 6 inside) := Seq.ax .infinity
  have old : Seq [inside] inside := Seq.top
  have a := exchange old.first fresh4
  have step : Seq [mem 4 6,inside] (ex 5 (conj (Formula.succAt 4 5) (mem 5 6))) :=
    old.second.spec.weak.mp Seq.top
  have b := Seq.gen 4 (exchange step fresh5).intro fresh4
  have out : Seq [inside] (ex 6 swapped) := Seq.witness 6 (a.pair b)
  exact (inf.obtainEx out (by simp [Fresh]) (by decide)).proof

private def infinityProof : Tree infiniteForm :=
  Tree.mp (Alpha.sound 32 (ex 6 swapped) infiniteForm (by decide)) rearrange

private def zeroPart (i : Nat) := ex 4 (conj (mem 4 i) (vacuous 4))
private def stepPart (i : Nat) :=
  all 4 (imp (mem 4 i) (ex 5 (conj (mem 5 i) (Formula.succAt 4 5))))
private def weakSet (i : Nat) := conj (zeroPart i) (stepPart i)
private def loose := all 6 (imp (weakSet 6) (mem 0 6))

private def init6 := all 4 (imp (vacuous 4) (mem 4 6))
private def next6 := all 4 (imp (mem 4 6) (all 5 (imp (Formula.succAt 4 5) (mem 5 6))))
private def strong := all 6 (imp init6 (imp next6 (mem 0 6)))

private theorem clear {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def forceZero : Seq [weakSet 6,strong] init6 := by
  have w : Seq [weakSet 6,strong] (weakSet 6) := Seq.top
  have z : Seq [weakSet 6,strong] (ex 8 (conj (mem 8 6) (vacuous 8))) :=
    Alpha.convert w.first (by decide)
  apply Seq.gen 4 _ (clear (by decide))
  apply Seq.intro
  apply Seq.obtainEx z.weak _ (clear (by decide)) (by decide)
  have h : Seq [conj (mem 8 6) (vacuous 8),vacuous 4,weakSet 6,strong]
      (conj (mem 8 6) (vacuous 8)) := Seq.top
  exact (((Seq.mp.liftTree emptyTransport).mp h.second).mp Seq.top.weak).mp h.first

private def forceStep : Seq [weakSet 6,strong] next6 := by
  have w : Seq [weakSet 6,strong] (weakSet 6) := Seq.top
  have h : Seq [mem 4 6,weakSet 6,strong] (ex 5 (conj (mem 5 6) (Formula.succAt 4 5))) :=
    w.second.spec.weak.mp Seq.top
  have z : Seq [mem 4 6,weakSet 6,strong] (ex 8 (conj (mem 8 6) (Formula.succAt 4 8))) :=
    Alpha.convert h (by decide)
  apply Seq.gen 4 _ (clear (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (clear (by decide))
  apply Seq.intro
  apply Seq.obtainEx z.weak _ (clear (by decide)) (by decide)
  have s : Seq [conj (mem 8 6) (Formula.succAt 4 8),Formula.succAt 4 5,
      mem 4 6,weakSet 6,strong] (conj (mem 8 6) (Formula.succAt 4 8)) := Seq.top
  exact (((Seq.mp.liftTree succTransport).mp s.second).mp Seq.top.weak).mp s.first

private def force : Tree (imp strong loose) := by
  have g : Seq [weakSet 6,strong] strong := Seq.top.weak
  have x := (g.spec.mp forceZero).mp forceStep
  exact (Seq.gen 6 x.intro (clear (by decide))).intro.proof

private def cut := (mem 0 6).defining
private def Γ := [cut,weakSet 9,next6,init6,loose]

private def cutAt4 : Seq Γ (iff (mem 4 10) (conj (mem 4 9) (mem 4 6))) :=
  (show Seq Γ cut from Seq.top).inst 4 (by decide)

private def cutAt5 : Seq Γ (iff (mem 5 10) (conj (mem 5 9) (mem 5 6))) :=
  (show Seq Γ cut from Seq.top).inst 5 (by decide)

private def cutZero : Seq Γ (zeroPart 10) := by
  have w : Seq Γ (weakSet 9) := Seq.top.weak
  have z : Seq Γ init6 := Seq.top.weak.weak.weak
  apply Seq.obtainEx w.first _ (clear (by decide)) (by decide)
  have e : Seq (conj (mem 4 9) (vacuous 4) :: Γ) (conj (mem 4 9) (vacuous 4)) := Seq.top
  have t := cutAt4.second.weak.mp (e.first.pair (z.spec.weak.mp e.second))
  exact Seq.witness 4 (t.pair e.second)

private def cutStep : Seq Γ (stepPart 10) := by
  have w : Seq Γ (weakSet 9) := Seq.top.weak
  have s : Seq Γ next6 := Seq.top.weak.weak
  apply Seq.gen 4 _ (clear (by decide))
  apply Seq.intro
  have a : Seq (mem 4 10 :: Γ) (conj (mem 4 9) (mem 4 6)) := cutAt4.first.weak.mp Seq.top
  have h := w.second.spec.weak.mp a.first
  have n := (s.spec.weak.mp a.second).spec
  apply Seq.obtainEx h _ (clear (by decide)) (by decide)
  have b : Seq (conj (mem 5 9) (Formula.succAt 4 5) :: mem 4 10 :: Γ)
      (conj (mem 5 9) (Formula.succAt 4 5)) := Seq.top
  have t := cutAt5.second.weak.weak.mp (b.first.pair (n.weak.mp b.second))
  exact Seq.witness 5 (t.pair b.second)

private def intersect : Seq Γ (mem 0 6) := by
  have n : Seq Γ loose := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (imp (weakSet 10) (mem 0 10)) := n.inst 10 (by decide)
  have d : Seq Γ cut := Seq.top
  exact (d.spec.first.mp (m.mp (cutZero.pair cutStep))).second

private def weaken : Tree (imp loose strong) := by
  have z : Seq [next6,init6,loose] (ex 9 (weakSet 9)) :=
    Alpha.convert (Seq.mp.liftTree infinityProof) (by decide)
  have sep : Seq [weakSet 9,next6,init6,loose] (ex 10 cut) := separationAt (mem 0 6)
  have m := Seq.obtainEx sep intersect (clear (by decide)) (by decide)
  have a := Seq.obtainEx z m (clear (by decide)) (by decide)
  exact (Seq.gen 6 a.intro.intro (clear (by decide))).intro.proof

/-- Literal names in natZ applied to the parameter at 0. -/
def original := all 1 (imp (conj
  (ex 2 (conj (mem 2 1) (all 3 (neg (mem 3 2)))))
  (all 2 (imp (mem 2 1) (ex 3 (conj (mem 3 1)
    (all 4 (iff (mem 4 3) (imp (neg (mem 4 2)) (eq 4 2))))))))) (mem 0 1))

def formal := fromB (B.ArithGraph.natural (m := 1) 0).body

def towardsFormal : Tree (imp original formal) := by
  have s : Seq [original] loose := Alpha.convert (show Seq [original] original from Seq.top) (by decide)
  have t := (Seq.mp.liftTree weaken).mp s
  have r : Seq [original] formal := Alpha.convert t (by decide)
  exact r.intro.proof

def towardsOriginal : Tree (imp formal original) := by
  have s : Seq [formal] strong := Alpha.convert (show Seq [formal] formal from Seq.top) (by decide)
  have t := (Seq.mp.liftTree force).mp s
  have r : Seq [formal] original := Alpha.convert t (by decide)
  exact r.intro.proof


end LTF.EXPORT.SchemeBody.Natural

#check LTF.EXPORT.SchemeBody.Natural.towardsFormal
#check LTF.EXPORT.SchemeBody.Natural.towardsOriginal
#print axioms LTF.EXPORT.SchemeBody.Natural.towardsFormal
#print axioms LTF.EXPORT.SchemeBody.Natural.towardsOriginal
