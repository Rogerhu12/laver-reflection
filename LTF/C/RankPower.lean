import LTF.C.RankPair
import LTF.C.LevelSubset

/-!
# Power sets in a directed limit level

For a member x, the hierarchy equation gives x ⊆ B at an earlier
index j. A single application of directedness to j and itself finds
a later index below the top. Its level contains every subset of x,
and belongs to the top level by the inclusion of that level in itself.
The power set axiom and downward closure then give the actual power set.
-/
namespace LTF.C.Hilbert.RankPower
open Formula
open RankRule (sub H)
open RankPair (input layer earlier limitPoint rule test)

def cover (x y : Nat) := all 55 (imp (sub 55 x) (mem 55 y))
def result := all 60 (imp (mem 60 31) (ex 61 (conj (mem 61 31) (cover 60 61))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def realize {Γ : List Formula} {p : Formula} {i : Nat} (j : Nat)
    (u : Seq Γ (p.change i j)) (a : p.allowed i j = true) : Seq Γ (ex i p) :=
  Seq.deny u.weak (Seq.top.inst j a)

private def start := earlier 30 60 2 13
private def up := limitPoint 2 2 36
private def outer := [start,ex 13 start,mem 60 31,input]
private def inner := layer 36 61 :: up :: outer

private def topRule {Γ : List Formula} (h : Seq Γ input) : Seq Γ (rule 30 31) := by
  have m : Seq Γ (imp (layer 30 31) (rule 30 31)) :=
    (h.first.inst 30 (by decide)).inst 31 (by decide)
  exact m.mp h.second.first

private def inside : Seq inner (mem 61 31) := by
  have h : Seq inner input := Seq.top.weak.weak.weak.weak.weak
  have r : Seq inner (iff (mem 61 31) (test 30 61)) := (topRule h).inst 61 (by decide)
  have u : Seq inner up := Seq.top.weak
  have p : Seq inner (sub 61 61) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have a : Seq inner (earlier 30 61 36 61) := Seq.pair u.first (Seq.pair Seq.top p)
  have e : Seq inner (ex 13 (earlier 30 61 36 13)) := realize 61 a (by decide)
  exact r.second.mp (realize 36 e (by decide))

private def includes : Seq inner (cover 60 61) := by
  have h : Seq inner input := Seq.top.weak.weak.weak.weak.weak
  have u : Seq inner up := Seq.top.weak
  have a : Seq inner start := Seq.top.weak.weak
  have r : Seq inner (imp (layer 36 61) (rule 36 61)) :=
    (h.first.inst 36 (by decide)).inst 61 (by decide)
  have t : Seq inner (iff (mem 55 61) (test 36 55)) := (r.mp Seq.top).inst 55 (by decide)
  apply Seq.gen 55 _ (fresh (by decide))
  apply Seq.intro
  have s : Seq (sub 55 60::inner) (sub 55 60) := Seq.top
  have v : Seq (sub 55 60::inner) (sub 55 13) :=
    Seq.gen 16 (Seq.intro (a.second.second.spec.weak.weak.mp (s.spec.weak.mp Seq.top)))
      (fresh (by decide))
  exact t.second.weak.mp (Seq.witness 2 (Seq.witness 13
    (Seq.pair u.second.first.weak (Seq.pair a.second.first.weak v))))

private def bound : Seq outer (ex 61 (conj (mem 61 31) (cover 60 61))) := by
  have h : Seq outer input := Seq.top.weak.weak.weak
  have a : Seq outer start := Seq.top
  have d : Seq outer (imp (conj (mem 2 30) (mem 2 30)) (ex 36 up)) :=
    (h.second.second.second.inst 2 (by decide)).inst 2 (by decide)
  apply Seq.obtainEx (d.mp (Seq.pair a.first a.first)) _ (fresh (by decide)) (by decide)
  have u : Seq (up::outer) up := Seq.top
  have e : Seq (up::outer) (ex 61 (layer 36 61)) :=
    Alpha.convert (h.second.second.first.spec.weak.mp u.first) (by decide)
  exact Seq.obtainEx e (Seq.witness 61 (Seq.pair inside includes))
    (fresh (by decide)) (by decide)

def derive : Tree (imp RankPair.input result) := by
  have r : Seq [input] (iff (mem 60 31) (test 30 60)) :=
    (topRule Seq.top).inst 60 (by decide)
  have d : Seq [input] result := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (r.first.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top bound (fresh (by decide)) (by decide)
  exact d.intro.proof

def isPower := all 55 (iff (mem 55 62) (sub 55 60))
def exactPower := all 60 (imp (mem 60 31) (ex 62 (conj (mem 62 31) isPower)))

/-- Downward closure converts a covering level to membership of the
set delivered by the power set axiom. -/
def power : Tree (imp RankPair.input exactPower) := by
  have h : Seq [input] input := Seq.top
  have s : Seq [input] LevelSubset.result :=
    (Seq.mp.liftTree LevelSubset.derive).mp (Seq.pair h.first h.second.first)
  have z : Seq [input] (imp (mem 61 31)
      (all 33 (imp (all 34 (imp (mem 34 33) (mem 34 61))) (mem 33 31)))) :=
    s.inst 61 (by decide)
  have c := (Seq.mp.liftTree derive).mp h
  have p : Seq [input] (ex 62 isPower) :=
    Alpha.convert ((Seq.ax .power).inst 60 (by decide)) (by decide)
  have d : Seq [input] exactPower := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (c.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx p.weak.weak _ (fresh (by decide)) (by decide)
    let Δ := [isPower,conj (mem 61 31) (cover 60 61),mem 60 31,input]
    have a : Seq Δ isPower := Seq.top
    have b : Seq Δ (conj (mem 61 31) (cover 60 61)) := Seq.top.weak
    have l : Seq Δ (imp (all 34 (imp (mem 34 62) (mem 34 61))) (mem 62 31)) :=
      (z.weak.weak.weak.mp b.first).inst 62 (by decide)
    have m : Seq Δ (iff (mem 34 62) (sub 34 60)) := a.inst 34 (by decide)
    have n : Seq Δ (imp (sub 34 60) (mem 34 61)) := b.second.inst 34 (by decide)
    have j := Seq.gen 34 (Seq.intro (n.weak.mp (m.first.weak.mp Seq.top))) (fresh (by decide))
    exact Seq.witness 62 (Seq.pair (l.mp j) a)
  exact d.intro.proof

end LTF.C.Hilbert.RankPower
