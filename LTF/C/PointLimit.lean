import LTF.C.CriticalColumns
import LTF.C.NoWitnessCode
import LTF.C.ConjunctionCode

/-! Induction on the given finite sequence, using just two downward
tests for the elementary map. -/
namespace LTF.C.Hilbert.PointLimit
open Formula OpenB LTF
open ChainTail (image ranged)
set_option maxRecDepth 8192

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def gap (x a : Nat) := ex 36 (conj (mem 36 a) (mem x 36))
def last (a : Nat) := ex 34 (conj (mem 34 a) (neg (gap 34 a)))
def good (a : Nat) := all 34 (imp (mem 34 a) (gap 34 a))

def reflects := all 47 (all 48 (imp (image 47 48)
  (conj (imp (last 48) (last 47))
    (all 46 (imp (image 46 46) (imp (gap 46 48) (gap 46 47)))))))

private def transfer := conj CriticalMove.result (conj CriticalMove.fixes reflects)
private def exempt (a : Nat) := imp (neg (eq 9 a)) (good a)
private def rule (x y : Nat) := imp (exempt x) (imp (mem y 1) (imp (image x y) (good y)))

private def noLast : Tree (imp (good 47) (neg (last 47))) := by
  let p := conj (mem 34 47) (neg (gap 34 47))
  have x : Seq [p,good 47] p := Seq.top
  have h : Seq [p,good 47] (good 47) := Seq.top.weak
  have n := Seq.gen 34 (Seq.deny (h.spec.mp x.first) x.second) (fr (by decide))
  exact (Seq.deny n.weak Seq.top).intro.proof

private def ofNoLast : Tree (imp (neg (last 48)) (good 48)) := by
  let Γ := [neg (gap 34 48),mem 34 48,neg (last 48)]
  have x : Seq Γ (last 48) := Seq.witness 34 (Seq.pair Seq.top.weak Seq.top)
  have h : Seq [mem 34 48,neg (last 48)] (gap 34 48) := Seq.raa x Seq.top.weak.weak
  exact (Seq.gen 34 h.intro (fr (by decide))).intro.proof

private def initCtx := [mem 46 9,image 9 48,mem 48 1,transfer]

/-- Each smaller point is fixed. A witness between it and the first image
is the initial point itself, so the gap test reflects down. -/
private def initGap : Seq initCtx (gap 46 9) := by
  have d : Seq initCtx transfer := Seq.top.weak.weak.weak
  have m : Seq initCtx (mem 46 9) := Seq.top
  have y : Seq initCtx (image 9 48) := Seq.top.weak
  have u : Seq initCtx (imp (mem 48 1) (imp (image 9 48) (mem 9 48))) :=
    d.first.inst 48 (by decide)
  have k := (u.mp Seq.top.weak.weak).mp y
  have f : Seq initCtx (imp (mem 46 9) (image 46 46)) := d.second.first.inst 46 (by decide)
  have e : Seq initCtx (imp (image 9 48) (conj (imp (last 48) (last 9))
      (all 46 (imp (image 46 46) (imp (gap 46 48) (gap 46 9)))))) :=
    (d.second.second.inst 9 (by decide)).spec
  have g : Seq initCtx (gap 46 48) := by
    let n := all 36 (neg (conj (mem 36 48) (mem 46 36)))
    have w : Seq (n::initCtx) n := Seq.top
    exact Seq.deny (Seq.pair k m).weak (w.inst 9 (by decide))
  exact ((e.mp y).second.spec.mp (f.mp m)).mp g

private def initGood : Tree (imp transfer (imp (mem 48 1) (imp (image 9 48) (good 9)))) := by
  have a := Seq.gen 46 initGap.intro (fr (by decide))
  have b := Seq.gen 34 (a.inst 34 (by decide)) (fr (by decide))
  exact b.intro.intro.intro.proof

private def advCtx := [image 47 48,mem 48 1,exempt 47,transfer]
private def premise : Seq advCtx (good 47) := by
  have d : Seq advCtx transfer := Seq.top.weak.weak.weak
  have t : Seq advCtx (exempt 47) := Seq.top.weak.weak
  have e : Seq (eq 9 47::advCtx) (eq 9 47) := Seq.top
  have u : Seq (eq 9 47::advCtx) (imp (mem 48 1) (imp (image 47 48) (good 47))) :=
    eqMove e ((Seq.mp.liftTree initGood).mp d.weak) (by decide)
  have w := ((u.mp Seq.top.weak.weak).mp Seq.top.weak).intro
  have n : Seq (neg (good 47)::advCtx) (neg (eq 9 47)) :=
    Seq.deny (w.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (t.weak.mp n) Seq.top

private def advance : Tree (all 47 (all 48 (imp transfer (rule 47 48)))) := by
  have d : Seq advCtx transfer := Seq.top.weak.weak.weak
  have h := (d.second.second.spec.spec.mp Seq.top).first
  have n := (Seq.mp.liftTree noLast).mp premise
  have w : Seq advCtx (neg (last 48)) := Seq.deny (h.weak.mp Seq.top) n.weak
  have r := (Seq.mp.liftTree ofNoLast).mp w
  exact Tree.generalize 47 (Tree.generalize 48 r.intro.intro.intro.intro.proof)

private def data := conj (succAt 0 6) (conj InitialIndex.initial
  (conj ChainTail.single (conj ranged Predecessor.result)))
private def inputs := conj data transfer
private def test (i : Nat) := imp (mem i 6) (all 26 (imp (ChainTail.atIndex i 26) (exempt 26)))

private def initSeq := [ChainTail.atIndex 4 26,mem 4 6,vacuous 4,inputs]
private def uniqueAtZero := conj (ChainTail.atIndex 4 37)
  (all 38 (imp (ChainTail.atIndex 4 38) (eq 37 38)))

private def identify : Seq initSeq (eq 9 26) := by
  have h : Seq initSeq inputs := Seq.top.weak.weak.weak
  have t := h.first.second.first
  have m : Seq initSeq ChainTail.single := h.first.second.second.first
  have y : Seq initSeq (ChainTail.atIndex 4 26) := Seq.top
  have u : Seq initSeq (imp (mem 4 6) (ex 37 uniqueAtZero)) := m.inst 4 (by decide)
  have z : Seq initSeq (eq 8 4) := ((Seq.mp.liftTree emptyUnique).mp t.first).mp Seq.top.weak.weak
  have x : Seq initSeq (ChainTail.atIndex 4 9) := eqMove z t.second (by decide)
  apply Seq.obtainEx (u.mp Seq.top.weak) _ (fr (by decide +kernel)) (by decide)
  have p : Seq (uniqueAtZero::initSeq) uniqueAtZero := Seq.top
  have a : Seq (uniqueAtZero::initSeq) (imp (ChainTail.atIndex 4 9) (eq 37 9)) :=
    p.second.inst 9 (by decide)
  have b : Seq (uniqueAtZero::initSeq) (imp (ChainTail.atIndex 4 26) (eq 37 26)) :=
    p.second.inst 26 (by decide)
  exact eqMove (a.mp x.weak) (b.mp y.weak) (by decide)

private def base : Tree (imp inputs (Induction.base (test 0))) := by
  have a : Seq initSeq (exempt 26) := Seq.intro (Seq.boom identify.weak Seq.top)
  have b := Seq.gen 26 a.intro (fr (by decide +kernel))
  exact (Seq.gen 4 b.intro.intro (fr (by decide +kernel))).intro.proof

private def nextSeq := [ChainTail.atIndex 25 26,mem 25 6,succAt 24 25,test 24,inputs]
private def progress : Seq nextSeq (good 26) := by
  have t : Seq nextSeq (ChainTail.atIndex 25 26) := Seq.top
  have j : Seq nextSeq (mem 25 6) := Seq.top.weak
  have i : Seq nextSeq (succAt 24 25) := Seq.top.weak.weak
  have d : Seq nextSeq (test 24) := Seq.top.weak.weak.weak
  have h : Seq nextSeq inputs := Seq.top.weak.weak.weak.weak
  have b := h.first.second.second.second
  have z := (b.second.spec.spec.mp i).mp j
  have g : Seq nextSeq (imp (ChainTail.atIndex 25 26) (mem 26 1)) :=
    (b.first.inst 25 (by decide)).inst 26 (by decide)
  have l : Seq nextSeq (imp (ChainTail.atIndex 24 27) (exempt 27)) :=
    (d.mp z.first).inst 27 (by decide)
  have a : Seq nextSeq (imp transfer (rule 27 26)) :=
    ((Seq.mp.liftTree advance).inst 27 (by decide +kernel)).inst 26 (by decide +kernel)
  have r := a.mp h.second
  apply Seq.obtainEx (z.second.spec.mp t) _ (fr (by decide +kernel)) (by decide)
  have p : Seq (Growth.prev::nextSeq) Growth.prev := Seq.top
  exact ((r.weak.mp (l.weak.mp p.first)).mp (g.mp t).weak).mp p.second

private def step := all 24 (imp (test 24) (all 25 (imp (succAt 24 25) (test 25))))
private def iterate : Tree (imp inputs (Induction.result (test 0))) := by
  have a : Seq nextSeq (exempt 26) := Seq.intro progress.weak
  have b := Seq.gen 26 a.intro (fr (by decide +kernel))
  have c := Seq.gen 25 b.intro.intro (fr (by decide +kernel))
  have z : Seq [inputs] step := Seq.gen 24 c.intro (fr (by decide +kernel))
  have r : Seq [inputs] (Induction.step (test 0)) := Alpha.convert z (by decide +kernel)
  have u := Induction.unrestricted (test 0) ⟨by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree u).mp ((Seq.mp.liftTree base).mp Seq.top)).mp r).intro.proof

def goal := DirectRules.guards (DirectRules.quantify PointSequence.vars
  (imp C2.matrix CriticalColumns.unbounded))

private def finalCtx :=
  [C2.matrix,succAt 81 0,succAt 80 81,StrictTail.natural 80,inputs]
private def index : Seq finalCtx (mem 80 6) := by
  have a : Seq finalCtx (succAt 80 81) := Seq.top.weak.weak
  have b : Seq finalCtx (succAt 81 0) := Seq.top.weak
  have d : Seq finalCtx inputs := Seq.top.weak.weak.weak.weak
  have i : Seq finalCtx (iff (mem 80 81) (imp (neg (mem 80 80)) (eq 80 80))) :=
    a.inst 80 (by decide)
  have j : Seq finalCtx (iff (mem 80 0) (imp (neg (mem 80 81)) (eq 80 81))) :=
    b.inst 80 (by decide)
  have k : Seq finalCtx (iff (mem 80 6) (imp (neg (mem 80 0)) (eq 80 0))) :=
    d.first.first.inst 80 (by decide)
  have u := i.second.mp (Seq.intro (Seq.ax (.refl 80)))
  have v := j.second.mp (Seq.intro (Seq.boom u.weak Seq.top))
  exact k.second.mp (Seq.intro (Seq.boom v.weak Seq.top))

private def endpoint : Seq finalCtx CriticalColumns.unbounded := by
  have h : Seq finalCtx inputs := Seq.top.weak.weak.weak.weak
  have n : Seq finalCtx (StrictTail.natural 80) := Seq.top.weak.weak.weak
  have m : Seq finalCtx C2.matrix := Seq.top
  have i : Seq finalCtx (ChainTail.atIndex 80 33) := m.first.first.first.first.first
  have e : Seq finalCtx (eq 34 27) := m.second.first.second
  have y : Seq finalCtx (image 33 34) := m.first.first.first.second.second
  have z : Seq finalCtx (image 33 27) := eqMove e y (by decide)
  have v := (Seq.mp.liftTree CriticalColumns.inSource).mp m
  have u : Seq finalCtx (imp (StrictTail.natural 80) (test 80)) :=
    ((Seq.mp.liftTree iterate).mp h).inst 80 (by decide)
  have l : Seq finalCtx (imp (ChainTail.atIndex 80 33) (exempt 33)) :=
    ((u.mp n).mp index).inst 33 (by decide)
  have a : Seq finalCtx (imp transfer (rule 33 27)) :=
    ((Seq.mp.liftTree advance).inst 33 (by decide +kernel)).inst 27 (by decide +kernel)
  exact (((a.mp h.second).mp (l.mp i)).mp v).mp z

private def conclude : Tree (imp inputs goal) := by
  have a := Seq.gen 51 endpoint.intro (fr (by decide +kernel))
  have b := Seq.gen 27 a (fr (by decide +kernel))
  have c := Seq.gen 53 b (fr (by decide +kernel))
  have d := Seq.gen 36 c (fr (by decide +kernel))
  have e := Seq.gen 34 d (fr (by decide +kernel))
  have f := Seq.gen 33 e (fr (by decide +kernel))
  have g := Seq.gen 81 f.intro.intro.intro (fr (by decide +kernel))
  exact (Seq.gen 80 g (fr (by decide +kernel))).intro.proof

private def fromStart : Tree (imp startPremise (imp CriticalMove.members
    (conj InitialIndex.initial (conj CriticalMove.result CriticalMove.fixes)))) := by
  let Γ := [CriticalMove.members,startPremise]
  have d : Seq Γ startPremise := Seq.top.weak
  have ord : Seq Γ CriticalMove.linear :=
    Alpha.convert d.second.second.first.first.second.second (by decide +kernel)
  have k := d.second.second.second
  have f : Seq Γ CriticalMove.fixes := Alpha.convert k.second.second.second (by decide +kernel)
  have n : Seq Γ (neg (EntryCanon.query 5 9 9)) := Alpha.convert k.second.second.first (by decide)
  have g : Seq Γ CriticalMove.given := Seq.pair k.first (Seq.pair n (Seq.pair f ord))
  have t := ((Seq.mp.liftTree CriticalMove.up).mp g).mp Seq.top
  have z : Seq Γ InitialIndex.initial :=
    Seq.pair d.first (Alpha.convert d.second.first (by decide))
  exact (Seq.pair z (Seq.pair t f)).intro.intro.proof

private def fromMap : Tree (imp sequenceMap (conj ChainTail.single ranged)) := by
  have h : Seq [sequenceMap] sequenceMap := Seq.top
  have s : Seq [sequenceMap] ChainTail.single := Alpha.convert h.first.second (by decide +kernel)
  have r : Seq [sequenceMap] ranged := Alpha.convert h.second (by decide +kernel)
  exact (Seq.pair s r).intro.proof

def fromTests : Seq context (imp reflects goal) := by
  have d0 : Seq context critical := Seq.top
  have d1 : Seq context start := Seq.top.weak
  have d2 : Seq context zeroIndex := Seq.top.weak.weak
  have d4 : Seq context sequenceMap := Seq.top.weak.weak.weak.weak
  have d5 : Seq context sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have d12 : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have s : Seq context startPremise := Seq.pair d2 (Seq.pair d1 (Seq.pair d12 d0))
  have z := ((Seq.mp.liftTree fromStart).mp s).mp FixedMotion.collect.second.second.first
  have r := (Seq.mp.liftTree fromMap).mp d4
  have p := PointSequence.collect.first.second.first
  have a : Seq context data := Seq.pair d5 (Seq.pair z.first
    (Seq.pair r.first (Seq.pair r.second p)))
  have b : Seq (reflects::context) transfer := Seq.pair z.second.first.weak
    (Seq.pair z.second.second.weak Seq.top)
  exact ((Seq.mp.liftTree conclude).mp (Seq.pair a.weak b)).intro

open AtomicClause (maps comparison bundle num)
open WitnessTransfer (matchesAt allFormulas existsAt)

/-- A single input tuple and a guarded formula code, with the two
interpretations read on that tuple and on any pointwise image tuple.
No agreement between the truth sets is part of this predicate. -/
def raw (p q : Formula) := conj WitnessTransfer.guard
  (conj (maps 10 6 3) (conj (iff p (existsAt 10 3 8))
    (all 11 (imp (conj (maps 11 6 4) Coordinate.moves) (iff q (existsAt 11 4 9))))))
def probe (p q : Formula) := Height.block [30,31,10] (raw p q)

private def decode (p q : Formula)
    (a : [raw p q,matchesAt].all (fun t => !t.occurs 11) = true)
    (b : (imp q p).occurs 11 = false)
    (c : [30,31,10].all (fun n => [imp q p,matchesAt].all (fun t => !t.occurs n)) = true) :
    Tree (imp matchesAt (imp (probe p q) (imp q p))) := by
  let Γ := [raw p q,matchesAt]
  have u : Seq Γ matchesAt := Seq.top.weak
  have t : Seq Γ (raw p q) := Seq.top
  have v : Seq Γ (imp q p) := by
    apply Seq.obtainEx (u.spec.mp t.second.first) _ (fr a) b
    have h : Seq (conj comparison allFormulas::Γ) (conj comparison allFormulas) := Seq.top
    have l : Seq (conj comparison allFormulas::Γ) (iff p (existsAt 10 3 8)) :=
      t.second.second.first.weak
    have r := t.second.second.second.spec.weak.mp (Seq.pair h.first.first h.first.second.first)
    have e := h.second.spec.spec.mp t.first.weak
    exact Seq.intro (l.second.weak.mp (e.second.weak.mp (r.first.weak.mp Seq.top)))
  exact (Height.unpack [30,31,10] v c).intro.intro.proof

def parsed := all 47 (all 48 (imp (image 47 48)
  (conj (probe (last 47) (last 48))
    (all 46 (imp (image 46 46) (probe (gap 46 47) (gap 46 48)))))))

private def atLast := decode (last 47) (last 48)
  (by decide +kernel) (by decide) (by decide +kernel)
private def atGap := decode (gap 46 47) (gap 46 48)
  (by decide +kernel) (by decide) (by decide +kernel)

private def readTests : Tree (imp matchesAt (imp parsed reflects)) := by
  let Γ := [image 47 48,parsed,matchesAt]
  have p : Seq Γ parsed := Seq.top.weak
  have m : Seq Γ matchesAt := Seq.top.weak.weak
  have t := p.spec.spec.mp Seq.top
  have l := ((Seq.mp.liftTree atLast).mp m).mp t.first
  have r := (Seq.mp.liftTree atGap).mp m
  have g : Seq Γ (all 46 (imp (image 46 46) (imp (gap 46 48) (gap 46 47)))) := by
    apply Seq.gen 46 _ (fr (by decide +kernel))
    exact Seq.intro (r.weak.mp (t.second.spec.weak.mp Seq.top))
  have w := Seq.gen 48 (Seq.pair l g).intro (fr (by decide +kernel))
  exact (Seq.gen 47 w (fr (by decide +kernel))).intro.intro.proof

def conjunctions := all 30 (all 31 (imp ConjunctionCode.ready ConjunctionCode.result))

def buildConjunctions : Tree (imp bundle conjunctions) := by
  have h : Seq [bundle] bundle := Seq.top
  have q := (Seq.mp.liftTree ConjunctionCode.derive).mp h
  have v := Seq.gen 31 q (fr (by decide +kernel))
  exact (Seq.gen 30 v (fr (by decide +kernel))).intro.proof

def constructors := conj conjunctions NoWitnessCode.allTests

def build : Tree (imp bundle constructors) := by
  have h : Seq [bundle] bundle := Seq.top
  have a := (Seq.mp.liftTree buildConjunctions).mp h
  have b := (Seq.mp.liftTree NoWitnessCode.fromBundle).mp h
  exact (Seq.pair a b).intro.proof

def localReading := all 7 (all 8 (all 9 (imp bundle (imp constructors parsed))))
def readings := ex 6 (conj num localReading)

private def useBundle : Tree (imp localReading
    (imp (ex 7 (ex 8 (ex 9 WitnessTransfer.matrix))) reflects)) := by
  let Γ := [WitnessTransfer.matrix,localReading]
  have m : Seq Γ WitnessTransfer.matrix := Seq.top
  have h : Seq Γ localReading := Seq.top.weak
  have c := (Seq.mp.liftTree build).mp m.first
  have d := ((Seq.mp.liftTree readTests).mp m.second).mp ((h.spec.spec.spec.mp m.first).mp c)
  exact (Height.unpack [7,8,9] d (by decide +kernel)).intro.intro.proof

def reflectTests : Tree (imp WitnessTransfer.allLengths (imp readings reflects)) := by
  let Γ := [conj num localReading,WitnessTransfer.allLengths]
  have t : Seq Γ (conj num localReading) := Seq.top
  have h : Seq Γ WitnessTransfer.allLengths := Seq.top.weak
  have d := ((Seq.mp.liftTree useBundle).mp t.second).mp (h.spec.mp t.first)
  exact (Height.unpack [6] d (by decide +kernel)).intro.intro.proof

def collect : Seq context (imp readings goal) := by
  have e : Seq context elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have w := (Seq.mp.liftTree WitnessTransfer.derive).mp e
  have r := (Seq.mp.liftTree reflectTests).mp w
  exact (fromTests.weak.mp (r.weak.mp Seq.top)).intro

def tape : Checked (universal (imp readings goal)) :=
  compile (PointSequence.universalize collect.proof 10)

#check collect
#check tape
#print axioms tape
end LTF.C.Hilbert.PointLimit
