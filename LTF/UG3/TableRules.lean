import LTF.UG3.TableCells
import LTF.UG3.Constructors

/-! The five guarded Tarski clauses. A constructor test supplies the
bound of the formula being read, before applying its absolute test. -/
namespace LTF.UG3.TableTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (sameIn RankInputs coordinateTest)
open Three (fresh need clause)
open EntryCanon (query)
open Relativize (equivalence)
set_option maxRecDepth 8192

def labels := conj (Labels.binary 0) (conj (Labels.binary 1)
  (conj Labels.unary (conj (Labels.binary 3) (Labels.binary 4))))

def obtainLabels (u : RankInputs) : Rule TruthBound.stage (imp Natural.hypotheses labels) := by
  let Γ := [Natural.hypotheses,TruthBound.stage]
  have s : Seq Γ TruthBound.stage := Seq.top.weak
  have h : Seq Γ Natural.hypotheses := Seq.top
  have a := ((Seq.mp.liftTree (Labels.equality u)).mp s).mp h
  have b := ((Seq.mp.liftTree (Labels.membership u)).mp s).mp h
  have c := ((Seq.mp.liftTree (Labels.negation u)).mp s).mp h
  have d := ((Seq.mp.liftTree (Labels.arrow u)).mp s).mp h
  have e := ((Seq.mp.liftTree (Labels.binder u)).mp s).mp h
  exact (Seq.pair a (Seq.pair b (Seq.pair c (Seq.pair d e)))).intro.intro.proof

def termAt (a : Nat) := query 8 a 10
def tested := all 49 (imp (atR 49) (sameIn 200 (termAt 49)))
def part (x a : Nat) := imp (mem x a) (atR x)
def limits (a : Nat) := conj (part 50 a) (part 51 a)
def scope := conj assignment (conj labels (conj tested (conj (limits 6) (limits 7))))

private def readQuery : Rule assignment tested := by
  let Γ := [atR 49,assignment]
  have u : Seq Γ assignment := Seq.top.weak
  have h := u.first.first.second.second.first
  have k : Seq Γ (imp (atR 8) (coordinateTest 200 (query 8 49 10) 49 10)) :=
    ((h.inst 8 (by decide)).inst 49 (by decide)).inst 10 (by decide)
  have d := readable (k.mp u.first.second.second) (Seq.pair (Seq.top : Seq Γ (atR 49)) u.second)
  exact (Seq.gen 49 d.intro (fresh (by decide))).intro.proof

private def positions : Rule assignment (conj (limits 6) (limits 7)) := by
  have u : Seq [assignment] assignment := Seq.top
  have t := u.first.first.first
  have p := u.first.second.first
  have a : Seq [assignment] (imp (atR 6) (all 41 (part 41 6))) := t.inst 6 (by decide)
  have b : Seq [assignment] (imp (atR 7) (all 41 (part 41 7))) := t.inst 7 (by decide)
  have x := a.mp p.first
  have y := b.mp p.second.second
  have i : Seq [assignment] (limits 6) :=
    Seq.pair (x.inst 50 (by decide)) (x.inst 51 (by decide))
  have j : Seq [assignment] (limits 7) :=
    Seq.pair (y.inst 50 (by decide)) (y.inst 51 (by decide))
  exact (Seq.pair i j).intro.proof

def prepare : Rule (conj assignment labels) scope := by
  let p := conj assignment labels
  have h : Seq [p] p := Seq.top
  have f := (Seq.mp.liftTree readQuery).mp h.first
  have k := (Seq.mp.liftTree positions).mp h.first
  exact (Seq.pair h.first (Seq.pair h.second (Seq.pair f k))).intro.proof

private def triple := [atR 52,atR 51,atR 50,scope]
private def double := [atR 52,atR 51,scope]

private def absoluteClause {k a b : Nat} {p : Formula}
    (s : Seq [scope] (Labels.binary k))
    (x : Seq [scope] (part 50 a)) (y : Seq [scope] (part 51 b))
    (d : SameAt triple p) : SameAt [scope] (clause k a b p) := by
  have t := s.spec.spec
  have q : Seq [need k a b,scope] (need k a b) := Seq.top
  have i := x.weak.mp q.first
  have j := y.weak.mp q.second.first
  have e := (t.weak.mp (Seq.pair i j)).spec.first.mp q.second.second
  have r := (Seq.pair i (Seq.pair j e)).intro
  have u : Seq triple (pair 50 51) := Seq.pair Seq.top.weak.weak Seq.top.weak
  have m := (t.weak.weak.weak.mp u).spec.second.mp (Seq.top : Seq triple (atR 52))
  have g := both (Relativize.member 200 50 a) (both (Relativize.member 200 51 b) m)
  exact allThree (implies g d) r (fresh (by decide +kernel))
    (fresh (by decide +kernel)) (fresh (by decide +kernel))

private def atCode : SameAt triple (termAt 52) := by
  have h : Seq triple scope := Seq.top.weak.weak.weak
  have k : Seq triple (imp (atR 52) (sameIn 200 (termAt 52))) :=
    h.second.second.first.inst 52 (by decide)
  exact k.mp Seq.top

private def atomicTest {p : Formula} (h : SameAt [] p) : SameAt triple (atomic p) := by
  have a : Seq triple scope := Seq.top.weak.weak.weak
  have x := a.first.first.first.second.second.first
  have w : Seq triple point :=
    Seq.pair x (Seq.pair a.first.second (Seq.pair Seq.top.weak.weak Seq.top.weak))
  exact (Seq.mp.liftTree (atomicAbs h)).mp w

def equalRule := clause 0 6 6 (iff (termAt 52) (atomic (eq 45 46)))
def memberRule := clause 1 6 6 (iff (termAt 52) (atomic (mem 45 46)))
def negRule := Three.unary (iff (termAt 52) (neg (termAt 51)))
def arrowRule := clause 3 7 7 (iff (termAt 52) (imp (termAt 50) (termAt 51)))
def allRule := clause 4 6 7 (iff (termAt 52) (Three.each 3 8 10 50 51))
def clauses := conj equalRule (conj memberRule (conj negRule (conj arrowRule allRule)))

private def equality : SameAt [scope] equalRule := by
  have h : Seq [scope] scope := Seq.top
  have m := h.second.second.second.first
  exact absoluteClause h.second.first.first m.first m.second
    (equivalence atCode (atomicTest (Relativize.equal 200 45 46)))

private def membership : SameAt [scope] memberRule := by
  have h : Seq [scope] scope := Seq.top
  have m := h.second.second.second.first
  exact absoluteClause h.second.first.second.first m.first m.second
    (equivalence atCode (atomicTest (Relativize.member 200 45 46)))

private def negation : SameAt [scope] negRule := by
  have h : Seq [scope] scope := Seq.top
  have u := h.second.first.second.second.first.spec
  let a := conj (mem 51 7) Three.notCode
  have t : Seq [a,scope] a := Seq.top
  have v := h.second.second.second.second.second.weak.mp t.first
  have b := (u.weak.mp v).spec.first.mp t.second
  have w : Seq double (atR 51) := Seq.top.weak
  have z : Seq double (atR 52) := Seq.top
  have k := (u.weak.weak.mp w).spec.second.mp z
  have c : Seq double tested := h.second.second.first.weak.weak
  have hx : Seq double (imp (atR 52) (sameIn 200 (termAt 52))) := c.inst 52 (by decide)
  have hy : Seq double (imp (atR 51) (sameIn 200 (termAt 51))) := c.inst 51 (by decide)
  have d := equivalence (hx.mp z) (Relativize.deny (hy.mp w))
  have p := implies (both (Relativize.member 200 51 7) k) d
  exact allTwo p (Seq.pair v b).intro (fresh (by decide +kernel)) (fresh (by decide +kernel))

private def arrow : SameAt [scope] arrowRule := by
  have h : Seq [scope] scope := Seq.top
  have m := h.second.second.second.second
  have c : Seq triple tested := h.second.second.first.weak.weak.weak
  have hx : Seq triple (imp (atR 50) (sameIn 200 (termAt 50))) := c.inst 50 (by decide)
  have hy : Seq triple (imp (atR 51) (sameIn 200 (termAt 51))) := c.inst 51 (by decide)
  have k := implies (hx.mp Seq.top.weak.weak) (hy.mp Seq.top.weak)
  exact absoluteClause h.second.first.second.second.second.first m.first m.second
    (equivalence atCode k)

private def binder : SameAt [scope] allRule := by
  have h : Seq [scope] scope := Seq.top
  have m := h.second.second.second
  have u : Seq triple quantData :=
    Seq.pair h.first.weak.weak.weak (Seq.pair Seq.top.weak.weak Seq.top.weak)
  have k := (Seq.mp.liftTree quantAbs).mp u
  exact absoluteClause h.second.first.second.second.second.second m.first.first m.second.second
    (equivalence atCode k)

def allClauses : Rule scope (sameIn 200 clauses) :=
  (both equality (both membership (both negation (both arrow binder)))).intro.proof

end LTF.UG3.TableTest
