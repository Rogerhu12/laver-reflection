import LTF.UG1.IncludeFix
import LTF.UG1.IncludeBase
import LTF.UG1.IncludePropagate
import LTF.UG1.IncludeId

/-! Adjacent rank levels agree on each assignment. Start at the first
critical point, where the map fixes every element, then move the
comparison through the full finite critical sequence. -/
namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (restricted inclusion)
open EntryCanon (query)
open LTF.UG1.Stage (stage)
open Limit (fresh fastRename)
set_option maxRecDepth 16384

namespace Include

private def levels (a b : Nat) := all 70 (all 71
  (imp (conj (stage a 70) (stage b 71)) (raw 70 71)))
private def pair (a x b y : Nat) := conj (mem a 82) (conj (stage a x)
  (conj (mem b 82) (conj (stage b y) (query 86 a b))))
private def crit := all 61 (imp (conj (mem 61 84) (stage 89 61)) (pointwise 61))
private def source := all 70 (all 71 (imp (query 86 70 71) (mem 70 84)))
private def basis := conj (mem 89 82) (conj source (conj crit (conj LTF.UG1.Stage.images rawBase)))
private def transfer := conj LTF.UG1.Stage.existsRank (conj LTF.UG1.Stage.images rawStep)

private def prepare : Rule restricted basis := by
  have h : Seq [restricted] restricted := Seq.top
  have k := h.first.first.second.second.second.first.second.second.second.first
  have f : Seq [restricted] (AtomicClause.maps 86 84 85) :=
    fastRename h.first.first.second.second.first.first (by decide +kernel)
  have u := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have v : Seq [restricted] (imp (AtomicClause.maps 86 84 85)
      (imp (query 86 70 71) (mem 70 84))) :=
    (((((Seq.mp.liftTree u).inst 86 (by decide +kernel)).inst 84 (by decide +kernel)).inst 85
      (by decide +kernel)).inst 70 (by decide +kernel)).inst 71 (by decide +kernel)
  have domain : Seq [restricted] source :=
    Seq.gen 70 (Seq.gen 71 (v.mp f) (fresh (by decide +kernel)))
      (fresh (by decide +kernel))
  have a := (Seq.mp.liftTree atCritical).mp h
  have b := (Seq.mp.liftTree LTF.UG1.Stage.transfer).mp h
  have c := (Seq.mp.liftTree byFixes).mp h
  exact (Seq.pair k.first (Seq.pair domain (Seq.pair a (Seq.pair b c)))).intro.proof

private def beginning : Rule basis (all 28 (imp (mem 28 82)
    (imp (query 86 89 28) (levels 89 28)))) := by
  let Γ := [conj (stage 89 70) (stage 28 71),query 86 89 28,mem 28 82,basis]
  have h : Seq Γ basis := Seq.top.weak.weak.weak
  have y : Seq Γ (conj (stage 89 70) (stage 28 71)) := Seq.top
  have t := h.second.second.second
  have r : Seq Γ (imp (pair 89 70 28 71) (query 86 70 71)) :=
    (((t.first.inst 89 (by decide +kernel)).inst 70 (by decide +kernel)).inst 28 (by decide +kernel)).inst 71 (by decide +kernel)
  have q := r.mp (Seq.pair h.first (Seq.pair y.first
    (Seq.pair Seq.top.weak.weak (Seq.pair y.second Seq.top.weak))))
  have d := h.second.first.spec.spec.mp q
  have p : Seq Γ (imp (conj (mem 70 84) (stage 89 70)) (pointwise 70)) :=
    h.second.second.first.inst 70 (by decide +kernel)
  have z : Seq Γ (imp (conj (mem 70 84) (conj (query 86 70 71) (pointwise 70))) (raw 70 71)) :=
    (t.second.inst 70 (by decide +kernel)).inst 71 (by decide +kernel)
  have a := z.mp (Seq.pair d (Seq.pair q (p.mp (Seq.pair d y.first))))
  have b := Seq.gen 70 (Seq.gen 71 a.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 28 b.intro.intro (fresh (by decide +kernel))).intro.proof

private def triple := conj (mem 27 82) (conj (mem 26 82) (conj (mem 28 82)
  (conj (query 86 27 26) (query 86 26 28))))

private def shift : Rule transfer (imp triple (imp (levels 27 26) (levels 26 28))) := by
  let Γ := [conj (stage 26 70) (stage 28 71),levels 27 26,triple,transfer]
  have h : Seq Γ transfer := Seq.top.weak.weak.weak
  have d : Seq Γ triple := Seq.top.weak.weak
  have m : Seq Γ (levels 27 26) := Seq.top.weak
  have l : Seq Γ (conj (stage 26 70) (stage 28 71)) := Seq.top
  have a : Seq Γ (imp (mem 27 82) (ex 61 (conj (mem 61 84) (stage 27 61)))) :=
    h.first.inst 27 (by decide +kernel)
  have v : Seq Γ (ex 69 (conj (mem 69 84) (stage 27 69))) := fastRename (a.mp d.first) (by decide +kernel)
  have y : Seq Γ (imp (pair 27 69 26 70) (query 86 69 70)) :=
    (((h.second.first.inst 27 (by decide +kernel)).inst 69 (by decide +kernel)).inst 26
      (by decide +kernel)).inst 70 (by decide +kernel)
  have z : Seq Γ (imp (pair 26 70 28 71) (query 86 70 71)) :=
    (((h.second.first.inst 26 (by decide +kernel)).inst 70 (by decide +kernel)).inst 28
      (by decide +kernel)).inst 71 (by decide +kernel)
  have q := z.mp (Seq.pair d.second.first (Seq.pair l.first
    (Seq.pair d.second.second.first (Seq.pair l.second d.second.second.second.second))))
  have k : Seq Γ (imp (conj (stage 27 69) (stage 26 70)) (raw 69 70)) :=
    (m.inst 69 (by decide +kernel)).inst 70 (by decide +kernel)
  have w : Seq Γ (imp (conj (query 86 69 70) (conj (query 86 70 71) (raw 69 70))) (raw 70 71)) :=
    (((h.second.second.inst 69 (by decide +kernel)).inst 70 (by decide +kernel)).inst 70
      (by decide +kernel)).inst 71 (by decide +kernel)
  have r : Seq Γ (raw 70 71) := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (mem 69 84) (stage 27 69)
    have u : Seq (p::Γ) p := Seq.top
    have x := y.weak.mp (Seq.pair d.first.weak (Seq.pair u.second (Seq.pair
      d.second.first.weak (Seq.pair l.first.weak d.second.second.second.first.weak))))
    exact w.weak.mp (Seq.pair x (Seq.pair q.weak (k.weak.mp (Seq.pair u.second l.first.weak))))
  exact (Seq.gen 70 (Seq.gen 71 r.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.intro.intro.proof

private def test (k : Nat) := imp (mem k 93) (all 26 (imp (query 87 k 26)
  (all 28 (imp (mem 28 82) (imp (query 86 26 28) (levels 26 28))))))
private def ingredients := conj Limit.input (conj basis transfer)

private def initial : Seq [ingredients] (Induction.base (test 0)) := by
  change Seq [ingredients] (all 4 (imp (vacuous 4) (test 4)))
  apply Seq.gen 4 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 26 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Γ := [query 87 4 26,mem 4 93,vacuous 4,ingredients]
  have h : Seq Γ ingredients := Seq.top.weak.weak.weak
  have i := h.first.second.first
  have e : Seq Γ (imp (vacuous 88) (imp (vacuous 4) (eq 88 4))) :=
    (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 88 (by decide +kernel)
  have x : Seq Γ (query 87 4 89) :=
    eqMove ((e.mp i.first.first).mp Seq.top.weak.weak) i.first.second (by decide +kernel)
  have u : Seq Γ (imp (mem 4 93) (Coordinate.singleAt 87 4)) := i.second.inst 4 (by decide +kernel)
  have v : Seq Γ (imp (query 87 4 89) (imp (query 87 4 26) (eq 89 26))) :=
    ((u.mp Seq.top.weak).inst 89 (by decide +kernel)).inst 26 (by decide +kernel)
  have z := (Seq.mp.liftTree beginning).mp h.second.first
  exact eqMove ((v.mp x).mp Seq.top) z (by decide +kernel)

private def advance : Seq [ingredients] (Induction.step (test 0)) := by
  change Seq [ingredients] (all 4 (imp (test 4) (all 5 (imp (succAt 4 5) (test 5)))))
  apply Seq.gen 4 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 26 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.gen 28 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  let Γ := [query 86 26 28,mem 28 82,query 87 5 26,mem 5 93,succAt 4 5,test 4,ingredients]
  have h : Seq Γ ingredients := Seq.top.weak.weak.weak.weak.weak.weak
  have q : Seq Γ (query 87 5 26) := Seq.top.weak.weak
  have k : Seq Γ (test 4) := Seq.top.weak.weak.weak.weak.weak
  let link := conj (query 87 4 27) (query 86 27 26)
  have f := h.first.second.second
  have r : Seq Γ (imp (succAt 4 5) (imp (mem 5 93)
      (conj (mem 4 93) (all 26 (imp (query 87 5 26) (ex 27 link)))))) :=
    (f.first.inst 4 (by decide +kernel)).inst 5 (by decide +kernel)
  have s := (r.mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak.weak
  have a : Seq Γ (imp (query 87 5 26) (mem 26 82)) :=
    (f.second.inst 5 (by decide +kernel)).inst 26 (by decide +kernel)
  have b : Seq Γ (imp (query 87 4 27) (mem 27 82)) :=
    (f.second.inst 4 (by decide +kernel)).inst 27 (by decide +kernel)
  have y : Seq Γ (imp (query 87 4 27)
      (all 28 (imp (mem 28 82) (imp (query 86 27 28) (levels 27 28))))) :=
    (k.mp s.first).inst 27 (by decide +kernel)
  have t := (Seq.mp.liftTree shift).mp h.second.second
  apply Seq.obtainEx (s.second.spec.mp q) _ (fresh (by decide +kernel)) (by decide +kernel)
  have l : Seq (link::Γ) link := Seq.top
  have c : Seq (link::Γ) (imp (mem 26 82) (imp (query 86 27 26) (levels 27 26))) :=
    (y.weak.mp l.first).inst 26 (by decide +kernel)
  have w : Seq (link::Γ) triple := Seq.pair (b.weak.mp l.first) (Seq.pair (a.mp q).weak
    (Seq.pair Seq.top.weak.weak (Seq.pair l.second Seq.top.weak)))
  exact (t.weak.mp w).mp ((c.mp (a.mp q).weak).mp l.second)

private def inductionTree : Rule ingredients (Induction.result (test 0)) := by
  have t := Induction.proof (test 0) ⟨by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree t).mp initial).mp advance).intro.proof

private def allTests : Rule restricted (Induction.result (test 0)) := by
  have h : Seq [restricted] restricted := Seq.top
  have i := (Seq.mp.liftTree Limit.prepare).mp h.first.first
  have b := (Seq.mp.liftTree prepare).mp h
  have r := (Seq.mp.liftTree LTF.UG1.Stage.supplyRanks).mp h
  have u := (Seq.mp.liftTree propagate).mp h
  have d : Seq [restricted] ingredients :=
    Seq.pair i (Seq.pair b (Seq.pair r (Seq.pair b.second.second.second.first u)))
  exact ((Seq.mp.liftTree inductionTree).mp d).intro.proof

private def canonical := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

private def endTest : Rule restricted (levels 27 90) := by
  let Γ := [restricted]
  have h : Seq Γ restricted := Seq.top
  have s := h.first.first
  have l := s.second.second.second.second
  have k := s.first
  have r := (Seq.mp.liftTree Limit.prepare).mp s
  have x : Seq Γ (iff (mem 80 81) (imp (neg (mem 80 80)) (eq 80 80))) :=
    k.second.second.first.inst 80 (by decide +kernel)
  have y : Seq Γ (iff (mem 80 93) (imp (neg (mem 80 81)) (eq 80 81))) :=
    k.second.second.second.first.inst 80 (by decide +kernel)
  have one := x.second.mp (Seq.intro (Seq.ax (.refl 80)))
  have two := y.second.mp (Seq.intro (Seq.boom one.weak Seq.top))
  have z : Seq Γ (imp (succAt 0 80) (Statement.inductiveAtZero.change 0 80)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 0 (by decide +kernel)).mp k.first).inst 80 (by decide +kernel)
  have a : Seq Γ (iff (query 87 80 27) (Descent.edge 87 80 27)) :=
    (((Seq.mp.liftTree canonical).inst 87 (by decide +kernel)).inst 80 (by decide +kernel)).inst 27 (by decide +kernel)
  have b : Seq Γ (iff (query 87 81 90) (Descent.edge 87 81 90)) :=
    (((Seq.mp.liftTree canonical).inst 87 (by decide +kernel)).inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have c : Seq Γ (iff (query 86 27 90) (Descent.edge 86 27 90)) :=
    (((Seq.mp.liftTree canonical).inst 86 (by decide +kernel)).inst 27 (by decide +kernel)).inst 90 (by decide +kernel)
  have range : Seq Γ (imp (query 87 81 90) (mem 90 82)) :=
    (r.second.second.second.inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have t : Seq Γ (imp (Statement.inductiveAtZero.change 0 80) (test 80)) :=
    ((Seq.mp.liftTree allTests).mp h).inst 80 (by decide +kernel)
  have u : Seq Γ (imp (query 87 80 27)
      (all 28 (imp (mem 28 82) (imp (query 86 27 28) (levels 27 28))))) :=
    ((t.mp (z.mp k.second.first)).mp two).inst 27 (by decide +kernel)
  have v : Seq Γ (imp (mem 90 82) (imp (query 86 27 90) (levels 27 90))) :=
    (u.mp (a.second.mp l.second.first)).inst 90 (by decide +kernel)
  exact ((v.mp (range.mp (b.second.mp l.second.second.first))).mp
    (c.second.mp l.second.second.second.second.second.second)).intro.proof

def finish : Rule restricted inclusion := by
  have h : Seq [restricted] restricted := Seq.top
  have d := (Seq.mp.liftTree endTest).mp h
  have k : Seq [restricted] (imp (conj (stage 27 30) (stage 90 91)) (raw 30 91)) :=
    (d.inst 30 (by decide +kernel)).inst 91 (by decide +kernel)
  have s := (Seq.mp.liftTree LTF.UG1.Stage.endpoints).mp h
  exact (((Seq.mp.liftTree useId).mp h).mp (k.mp s)).intro.proof

end Include

/-- G05. Elementarity of the actual identity graph on the two given levels. -/
def includeLevels : Rule restricted inclusion := Include.finish

end LTF.UG1
