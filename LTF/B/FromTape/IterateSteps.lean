import LTF.B.FromTape.IterateIndices
import LTF.C.Restriction
import LTF.C.Alpha

/-! Convert the existential recursion step to the universal one.
Use the same graph f (name 2) and the same endpoint y (name 0).
Name 1 is its successor. A final bound-name conversion restores the
literal graph-query binders of ArithGraph.steps in an eight-slot context. -/
namespace LTF.B.FromTape.Iterate
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Restriction (unordered)

def entryAt (n i a : Nat) :=
  ex n (conj (mem n 2) (ex (n+1) (ex (n+2) (conj (unordered (n+1) i i (n+3))
    (conj (unordered (n+2) i a (n+3)) (unordered n (n+1) (n+2) (n+3)))))))

def query := entryAt 12

def point (i : Nat) :=
  ex 10 (conj (entryAt 11 i 10) (all 11 (imp (query i 11) (eq 10 11))))

def values := all 9 (imp (interval 9) (point 9))
def frame := conj (nat 0) (conj (Formula.succAt 0 1) values)

/-- Both graph presentations have this same second conjunct. -/
def fromFunction : Tree (imp (fromB (B.EmbeddingFormula.functionOn (2 : Fin 9) 1).body)
    values) := by
  let f := fromB (B.EmbeddingFormula.functionOn (2 : Fin 9) 1).body
  have h : Seq [f] f := Seq.top
  exact h.second.intro.proof

private def comparison : Tree (imp (point 8)
    (imp (query 8 18) (imp (query 8 21) (eq 18 21)))) := by
  let Δ := [query 8 21,query 8 18,point 8]
  let b := conj (entryAt 11 8 10) (all 11 (imp (query 8 11) (eq 10 11)))
  have h : Seq Δ (ex 10 b) := Seq.top.weak.weak
  have u : Seq Δ (query 8 18) := Seq.top.weak
  have v : Seq Δ (query 8 21) := Seq.top
  have c : Seq (b::Δ) b := Seq.top
  have e : Seq (b::Δ) (eq 10 18) := (c.second.inst 18 (by decide)).mp u.weak
  have d : Seq (b::Δ) (eq 10 21) := (c.second.inst 21 (by decide)).mp v.weak
  have r : Seq (b::Δ) (eq 18 21) := eqMove e d rfl
  exact (Seq.obtainEx h r (fresh (by decide)) (by decide)).intro.intro.intro.proof

private def previous : Tree (imp (point 8) (imp (query 8 18) (imp (query 8 10) (eq 18 10)))) :=
  specialize 21 10 comparison (by decide)

private def following : Tree (imp (point 9) (imp (query 9 19) (imp (query 9 11) (eq 19 11)))) :=
  specialize 21 11 (specialize 18 19 (specialize 8 9 comparison (by decide))
    (by decide)) (by decide)

def edge := conj (mem 8 0) (conj (Formula.succAt 8 9) (conj (query 8 10) (query 9 11)))
def observed := conj (Formula.succAt 8 17) (conj (query 8 18) (query 17 19))

def matchValues : Tree (imp (conj frame edge)
    (imp observed (conj (eq 18 10) (eq 19 11)))) := by
  let Δ := [observed,conj frame edge]
  have w : Seq Δ observed := Seq.top
  have h : Seq Δ (conj frame edge) := Seq.top.weak
  have f := h.first
  have t := h.second
  have m := ((((Seq.mp.liftTree indices).mp f.first).mp f.second.first).mp
    t.first).mp t.second.first
  have a : Seq Δ (point 8) := (f.second.second.inst 8 (by decide)).mp m.first
  have b : Seq Δ (point 9) := f.second.second.spec.mp m.second
  have e := ((Seq.mp.liftTree uniqueSuccessor).mp w.first).mp t.second.first
  have v : Seq Δ (query 9 19) := eqMove e w.second.second (by decide)
  have l := (((Seq.mp.liftTree previous).mp a).mp w.second.first).mp t.second.second.first
  have r := (((Seq.mp.liftTree following).mp b).mp v).mp t.second.second.second
  exact (l.pair r).intro.intro.proof

def row (p : Formula) := conj (Formula.succAt 8 17) (conj (query 8 18) (conj (query 17 19) p))
def witnesses (p : Formula) := ex 17 (ex 18 (ex 19 (row p)))
def samples (p : Formula) := all 8 (imp (mem 8 0) (witnesses p))
def target (p : Formula) := (p.change 18 10).change 19 11
def steps (p : Formula) :=
  all 8 (imp (mem 8 0) (all 9 (imp (Formula.succAt 8 9)
    (all 10 (imp (query 8 10) (all 11 (imp (query 9 11) (target p))))))))

/-- Exactly the variable conditions needed for the two substitutions
and the six quantifier rules. -/
structure Ready (p : Formula) : Prop where
  left : p.allowed 18 10 = true
  right : (p.change 18 10).allowed 19 11 = true
  oldJ : (target p).occurs 17 = false
  oldA : (target p).occurs 18 = false
  oldB : (target p).occurs 19 = false
  newJ : (samples p).occurs 9 = false
  newA : (samples p).occurs 10 = false
  newB : (samples p).occurs 11 = false

variable {p q : Formula}

private def hide (i : Nat) (d : Seq [p] q) (h : q.occurs i = false) : Seq [ex i p] q :=
  Seq.obtainEx Seq.top (d.intro.weak.weak.mp Seq.top) (by simp [Fresh,ex,occurs]) h

private def convertRow (h : Ready p) :
    Tree (imp (witnesses p) (imp (conj frame edge) (target p))) := by
  let Δ := [conj frame edge,row p]
  have r : Seq Δ (row p) := Seq.top.weak
  have w : Seq Δ observed := r.first.pair (r.second.first.pair r.second.second.first)
  have e := ((Seq.mp.liftTree matchValues).mp (show Seq Δ (conj frame edge) from Seq.top)).mp w
  have u := eqMove e.first r.second.second.second h.left
  have v : Seq Δ (target p) := eqMove e.second u h.right
  have a := hide 19 v.intro (by rw [occurs,h.oldB] <;> decide)
  have b := hide 18 a (by rw [occurs,h.oldA] <;> decide)
  have c := hide 17 b (by rw [occurs,h.oldJ] <;> decide)
  exact c.intro.proof

def convertSteps (h : Ready p) : Tree (imp frame (imp (samples p) (steps p))) := by
  let Δ := [mem 8 0,samples p,frame]
  have m : Seq Δ (mem 8 0) := Seq.top
  have s : Seq Δ (samples p) := Seq.top.weak
  have f : Seq Δ frame := Seq.top.weak.weak
  have w := (Seq.mp.liftTree (convertRow h)).mp (s.spec.mp m)
  let Λ := [query 9 11,query 8 10,Formula.succAt 8 9] ++ Δ
  have a : Seq Λ (Formula.succAt 8 9) := Seq.top.weak.weak
  have b : Seq Λ (query 8 10) := Seq.top.weak
  have c : Seq Λ (query 9 11) := Seq.top
  have e : Seq Λ edge := m.weak.weak.weak.pair (a.pair (b.pair c))
  have t := w.weak.weak.weak.mp (f.weak.weak.weak.pair e)
  have k : Fresh 11 (query 8 10::Formula.succAt 8 9::Δ) :=
    (((((fresh (i := 11) (Δ := [frame]) (by decide)).cons h.newB).cons (by decide)).cons
      (by decide)).cons (by decide))
  have j : Fresh 10 (Formula.succAt 8 9::Δ) :=
    (((fresh (i := 10) (Δ := [frame]) (by decide)).cons h.newA).cons (by decide)).cons (by decide)
  have i : Fresh 9 Δ :=
    ((fresh (i := 9) (Δ := [frame]) (by decide)).cons h.newJ).cons (by decide)
  have x := Seq.gen 11 t.intro k
  have y := Seq.gen 10 x.intro j
  have z := Seq.gen 9 y.intro i
  have g : Fresh 8 [samples p,frame] :=
    (fresh (i := 8) (Δ := [frame]) (by decide)).cons (by simp [samples,occurs])
  exact (Seq.gen 8 z.intro g).intro.intro.proof

def addition := Formula.succAt 18 19

private theorem readyAdd : Ready addition :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def addSteps := fromB (B.ArithGraph.steps
  (fun _ a b => B.ArithGraph.successor a b) (6 : Fin 8) 0 2).body

/-- The first query in ArithGraph.steps binds 11, 12, 13, 14,
whereas query binds 12, 13, 14, 15. Thus literal equality is false. -/
theorem addSteps_ne_steps : addSteps ≠ steps addition := by decide

/-- Bound-name conversion supplies a Hilbert implication between the
distinct formulas, while preserving the literal ArithGraph.steps target. -/
def addShape : Tree (imp (steps addition) addSteps) :=
  Alpha.sound 32 _ _ (by decide)

def convertAdd : Tree (imp frame (imp (samples addition) addSteps)) := by
  have h : Seq [samples addition,frame] (steps addition) :=
    ((Seq.mp.liftTree (convertSteps readyAdd)).mp Seq.top.weak).mp Seq.top
  exact ((Seq.mp.liftTree addShape).mp h).intro.intro.proof

def stepTape : B.Tape := (compile convertAdd).val

theorem stepCheck :
    B.check .zf stepTape (toB (imp frame (imp (samples addition) addSteps))) = true :=
  (compile convertAdd).property

#check convertSteps
#check convertAdd
#check stepCheck
#print axioms convertSteps
#print axioms addShape
#print axioms stepCheck

end LTF.B.FromTape.Iterate
