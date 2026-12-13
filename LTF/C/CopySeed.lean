import LTF.C.FastAlpha
import LTF.C.GuardedGeometry

/-! Instantiate the predecessor goal with the same two links of the
original chain. Close the old slots before renaming the predecessor
and the length. The intermediate old graph 7 uses EntryCanon.query
until it can safely be renamed to 87. -/
namespace LTF.C.Hilbert.C2.Geometry.CopySeed
open Formula LTF
open Descent (edge)
open EntryCanon (query)
open OpenB (read)
set_option maxRecDepth 8192

def names := [80,81,82,83,84,85,86,87,88,89,90,93,95,27]
def copyGoal := Statement.backwards (Height.block names seed)

def oldNames := [31,0,1,2,3,4,5,7,8,9,36,6,33,34]
private def oldRanks := conj OpenB.low (conj OpenB.high (conj OpenB.aboveω
  (conj OpenB.increasing (conj OpenB.domainStage OpenB.targetStage))))
private def oldChain := conj OpenB.sequenceMap (conj OpenB.zeroIndex
  (conj OpenB.start (conj OpenB.critical OpenB.iteration)))
private def fixedData := conj OpenB.natArg (conj OpenB.sequenceDomain
  (conj oldRanks (conj OpenB.elementary oldChain)))
private def oldLast := conj (query 7 30 33) (conj (query 7 31 34) (conj (query 7 0 36)
  (conj (mem 33 34) (conj (mem 34 36) (conj (query 5 33 34) (query 5 34 36))))))
private def oldSize := conj (StrictTail.natural 30) (conj (succAt 30 31)
  (conj (succAt 31 0) (conj OpenB.sequenceDomain OpenB.natArg)))
def oldSeed := conj oldSize (conj oldRanks
  (conj OpenB.elementary (conj oldChain oldLast)))
private def packed := Height.block oldNames oldSeed
private def oldGoal := all 31 (imp (succAt 31 0) (all 30 (imp (StrictTail.natural 30)
  (imp (succAt 30 31) packed))))

private def gather : Seq OpenB.context fixedData := by
  have a : Seq OpenB.context oldRanks := Seq.pair
    Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
      Seq.top.weak.weak.weak.weak.weak.weak.weak))))
  have b : Seq OpenB.context oldChain := Seq.pair Seq.top.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak (Seq.pair Seq.top Seq.top.weak.weak.weak)))
  exact Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
    (Seq.pair Seq.top.weak.weak.weak.weak.weak (Seq.pair a
      (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak b)))

private def pack {Γ : List Formula} {p : Formula} (s : Seq Γ p) :
    (vs : List Nat) → Seq Γ (Height.block vs p)
  | [] => s
  | v :: vs => Seq.witness v (pack s vs)

private def assemble : Tree (imp fixedData (imp (succAt 31 0)
    (imp (StrictTail.natural 30) (imp (succAt 30 31) (imp PointSequence.witnesses packed))))) := by
  let Γ := [succAt 30 31,StrictTail.natural 30,succAt 31 0,fixedData]
  let Δ := PointSequence.matrix :: Γ
  have h : Seq Δ PointSequence.matrix := Seq.top
  have u : Seq Δ fixedData := Seq.top.weak.weak.weak.weak
  have a := h.first.first.first
  have b := h.first.first.second
  have t : Seq Δ oldLast := Seq.pair a.first.first (Seq.pair a.second.first.first
    (Seq.pair b.second.first.first (Seq.pair h.first.second.first
      (Seq.pair h.first.second.second (Seq.pair a.second.second b.second.second)))))
  have l : Seq Δ oldSize := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak
    (Seq.pair Seq.top.weak.weak.weak (Seq.pair u.second.first u.first)))
  have k := u.second.second
  have d : Seq Δ oldSeed := Seq.pair l (Seq.pair k.first
    (Seq.pair k.second.first (Seq.pair k.second.second t)))
  have r := Height.unpack PointSequence.vars (pack d oldNames) (by decide +kernel)
  exact r.intro.intro.intro.intro.intro.proof

private def raw : Seq OpenB.context oldGoal := by
  let Γ := succAt 30 31 :: StrictTail.natural 30 :: succAt 31 0 :: OpenB.context
  have f : Seq Γ PointSequence.terminal := PointSequence.collect.second.weak.weak.weak
  have p := ((f.spec.spec.mp Seq.top.weak).mp Seq.top).mp Seq.top.weak.weak
  have w : Seq Γ fixedData := gather.weak.weak.weak
  have d := ((((Seq.mp.liftTree assemble).mp w).mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have z := Seq.gen 30 (d.mp p).intro.intro ((OpenB.bound10 30 (by decide)).cons (by decide))
  exact Seq.gen 31 z.intro (OpenB.bound10 31 (by decide))

private def qChain := conj (read (B.EmbeddingFormula.mapsTo (87 : Fin 100) 93 82))
  (conj (vacuous 88) (conj (query 87 88 89)
    (conj (read (B.EmbeddingFormula.firstMoved (86 : Fin 100) 82 89))
      (all 94 (imp (mem 94 81) (read (B.EmbeddingFormula.iterateAt (87 : Fin 100) 86 94)))))))
private def qLast := conj (query 87 0 95) (conj (query 87 80 27) (conj (query 87 81 90)
  (conj (mem 95 27) (conj (mem 27 90) (conj (query 86 95 27) (query 86 27 90))))))
def qSeed := conj sizeFacts (conj ranks
  (conj (read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)) (conj qChain qLast)))
private def qGoal := Statement.backwards (Height.block names qSeed)

private def canonical : Tree (imp qSeed seed) := by
  have h : Seq [qSeed] qSeed := Seq.top
  have e : Seq [qSeed] (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))
  have s := e.inst 87 (by decide)
  have j := e.inst 86 (by decide)
  have a := h.second.second.second.first
  have b := h.second.second.second.second
  have u : Seq [qSeed] chain := Seq.pair a.first (Seq.pair a.second.first
    (Seq.pair (((s.inst 88 (by decide)).inst 89 (by decide)).first.mp a.second.second.first)
      a.second.second.second))
  have t := b.second.second.second
  have v : Seq [qSeed] last := Seq.pair (((s.inst 0 (by decide)).inst 95 (by decide)).first.mp b.first)
    (Seq.pair (((s.inst 80 (by decide)).inst 27 (by decide)).first.mp b.second.first)
      (Seq.pair (((s.inst 81 (by decide)).inst 90 (by decide)).first.mp b.second.second.first)
        (Seq.pair t.first (Seq.pair t.second.first
          (Seq.pair (((j.inst 95 (by decide)).inst 27 (by decide)).first.mp t.second.second.first)
            (((j.inst 27 (by decide)).inst 90 (by decide)).first.mp t.second.second.second))))))
  exact (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair u v)))).intro.proof

def reverse : Rule seed qSeed := by
  have h : Seq [seed] seed := Seq.top
  have e : Seq [seed] (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))
  have s := e.inst 87 (by decide)
  have j := e.inst 86 (by decide)
  have a := h.second.second.second.first
  have b := h.second.second.second.second
  have u : Seq [seed] qChain := Seq.pair a.first (Seq.pair a.second.first
    (Seq.pair (((s.inst 88 (by decide)).inst 89 (by decide)).second.mp a.second.second.first)
      a.second.second.second))
  have t := b.second.second.second
  have v : Seq [seed] qLast := Seq.pair (((s.inst 0 (by decide)).inst 95 (by decide)).second.mp b.first)
    (Seq.pair (((s.inst 80 (by decide)).inst 27 (by decide)).second.mp b.second.first)
      (Seq.pair (((s.inst 81 (by decide)).inst 90 (by decide)).second.mp b.second.second.first)
        (Seq.pair t.first (Seq.pair t.second.first
          (Seq.pair (((j.inst 95 (by decide)).inst 27 (by decide)).second.mp t.second.second.first)
            (((j.inst 27 (by decide)).inst 90 (by decide)).second.mp t.second.second.second))))))
  exact (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair u v)))).intro.proof

private def liftNames {p q : Formula} (d : Tree (imp p q)) : (vs : List Nat) →
    Tree (imp (Height.block vs p) (Height.block vs q))
  | [] => d
  | v :: vs => Stage.liftEx v (liftNames d vs)

private def underImp {p q : Formula} (a : Formula) (d : Tree (imp p q)) :
    Tree (imp (imp a p) (imp a q)) := by
  have h : Seq [a,imp a p] (imp a p) := Seq.top.weak
  exact ((Seq.mp.liftTree d).mp (h.mp Seq.top)).intro.proof

def underBackwards {p q : Formula} (d : Tree (imp p q)) :
    Tree (imp (Statement.backwards p) (Statement.backwards q)) :=
  DirectRules.underAll 1 (underImp (Statement.successor 1 0) (DirectRules.underAll 0
    (underImp Statement.inductiveAtZero (underImp (Statement.successor 0 1) d))))

private theorem renamed : FastAlpha.agrees 256 oldGoal qGoal := by decide +kernel

private def renameSeed : Tree (imp oldGoal qGoal) :=
  FastAlpha.convert 256 oldGoal qGoal renamed

def collect : Seq OpenB.context copyGoal :=
  (Seq.mp.liftTree (underBackwards (liftNames canonical names))).mp
    ((Seq.mp.liftTree renameSeed).mp raw)

#check collect
#print axioms collect
end LTF.C.Hilbert.C2.Geometry.CopySeed
