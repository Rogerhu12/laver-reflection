import LTF.B.FromTape.IterateRange

/-! Convert the domain and graph tests of addZ. The implementation
orders the two variables of the uniqueness equality oppositely. Its
pairs-only test requires each recorded value to be a natural. -/
namespace LTF.B.FromTape.Iterate.Assemble
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Restriction (unordered)
open Body.Witness.Index (sound)

def ordered := ex 11 (ex 12 (conj (unordered 11 9 9 13)
  (conj (unordered 12 9 10 13) (unordered 8 11 12 13))))

def oldPairs := all 8 (imp (mem 8 2) (ex 9 (ex 10 (conj (interval 9) ordered))))
def pairs := all 8 (imp (mem 8 2)
  (ex 9 (ex 10 (conj (leq 9 0) (conj (nat 10) ordered)))))

private def recorded : Tree (imp (ex 8 (conj (mem 8 2) ordered)) (query 9 10)) := sound rfl

def strengthen : Tree (imp (Formula.succAt 0 1)
    (imp (all 9 (Range.good 9)) (imp oldPairs pairs))) := by
  let Δ := [mem 8 2,oldPairs,all 9 (Range.good 9),Formula.succAt 0 1]
  let cell := conj (interval 9) ordered
  have m : Seq Δ (mem 8 2) := Seq.top
  have f : Seq Δ oldPairs := Seq.top.weak
  have n : Seq Δ (all 9 (Range.good 9)) := Seq.top.weak.weak
  have s : Seq Δ (Formula.succAt 0 1) := Seq.top.weak.weak.weak
  have d : Seq Δ (iff (interval 9) (leq 9 0)) := s.inst 9 (by decide)
  have h : Seq (cell::ex 10 cell::Δ) cell := Seq.top
  have e := (Seq.mp.liftTree recorded).mp (Seq.witness 8 (m.weak.weak.pair h.second))
  have k := n.spec.weak.weak.mp h.first
  have v : Seq (cell::ex 10 cell::Δ) (nat 10) := (k.inst 10 (by decide)).mp e
  have u := Seq.witness 9 (Seq.witness 10
    ((d.first.weak.weak.mp h.first).pair (v.pair h.second)))
  have a : Seq (ex 10 cell::Δ)
      (ex 9 (ex 10 (conj (leq 9 0) (conj (nat 10) ordered)))) :=
    Seq.obtainEx Seq.top u (fresh (by decide)) (by decide)
  have b := Seq.obtainEx (f.spec.mp m) a (fresh (by decide)) (by decide)
  exact (Seq.gen 8 b.intro (fresh (by decide))).intro.intro.intro.proof

private def reverseEq : Tree (imp (eq 10 11) (eq 11 10)) := by
  have u : Seq [eq 10 11] (imp (eq 10 12) (eq 11 12)) :=
    (Seq.ax (.eqChange 10 11 (eq 10 12) rfl)).mp Seq.top
  have g := Seq.gen 12 u (fresh (by decide))
  have k : Seq [eq 10 11] (imp (eq 10 10) (eq 11 10)) := g.inst 10 (by decide)
  exact (k.mp (Seq.ax (.refl 10))).intro.proof

def total := all 9 (imp (leq 9 0)
  (ex 10 (conj (entryAt 11 9 10) (all 11 (imp (query 9 11) (eq 11 10))))))

def totalSingle : Tree (imp frame total) := by
  let Δ := [leq 9 0,frame]
  let b := conj (entryAt 11 9 10) (all 11 (imp (query 9 11) (eq 10 11)))
  have m : Seq Δ (leq 9 0) := Seq.top
  have h : Seq Δ frame := Seq.top.weak
  have d : Seq Δ (iff (interval 9) (leq 9 0)) := h.second.first.inst 9 (by decide)
  have x : Seq Δ (ex 10 b) := h.second.second.spec.mp (d.second.mp m)
  have c : Seq (b::Δ) b := Seq.top
  have r := (Seq.mp.liftTree reverseEq).mp (c.second.spec.weak.mp Seq.top)
  have k := Seq.gen 11 r.intro (fresh (by decide))
  have q := Seq.witness 10 (c.first.pair k)
  have z := Seq.obtainEx x q (fresh (by decide)) (by decide)
  exact (Seq.gen 9 z.intro (fresh (by decide))).intro.proof

def begins := ex 3 (ex 21 (conj (vacuous 3) (conj (query 3 21) (eq 31 21))))

private def initial : Tree (imp Range.start begins) := by
  have z : Seq [Range.start] Range.start := Seq.top
  have a : Seq [Range.first 21,Range.start] (Range.first 21) := Seq.top
  have k := Seq.witness 3 (Seq.witness 21 (z.second.first.weak.pair (a.second.pair a.first)))
  exact (Seq.obtainEx z.second.second k (fresh (by decide)) (by decide)).intro.proof

def finalValue := query 0 32
def graph := conj pairs (conj total (conj begins (conj addSteps finalValue)))
def normalized := conj (nat 31) (conj (nat 0) (ex 2 graph))
def evidence := conj frame (conj oldPairs (conj Range.start (conj addSteps finalValue)))

def assemble : Tree (imp evidence normalized) := by
  have h : Seq [evidence] evidence := Seq.top
  have f := h.first
  have z := h.second.second.first
  have w := h.second.second.second
  have r := (((Seq.mp.liftTree Range.allValues).mp f).mp z).mp w.first
  have p := (((Seq.mp.liftTree strengthen).mp f.second.first).mp r).mp h.second.first
  have t := (Seq.mp.liftTree totalSingle).mp f
  have a := (Seq.mp.liftTree initial).mp z
  have b : Seq [evidence] graph := p.pair (t.pair (a.pair w))
  exact (z.first.pair (f.first.pair (Seq.witness 2 b))).intro.proof

def implementation := fromB (B.ArithGraph.addition (31 : Fin 33) 0 32).body

def renameGraph : Tree (imp normalized implementation) := sound rfl

def add : Tree (imp evidence implementation) := by
  have a : Seq [evidence] normalized := (Seq.mp.liftTree assemble).mp Seq.top
  exact ((Seq.mp.liftTree renameGraph).mp a).intro.proof

#check add
#print axioms assemble
#print axioms renameGraph
#print axioms add

end LTF.B.FromTape.Iterate.Assemble
