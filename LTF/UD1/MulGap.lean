import LTF.UD1.MulCompare
import LTF.UD1.AddBlocks

/-! Separation of non-overlapping digit blocks. Suppose q < q' and
r < b. The entry at q of the longer multiplication history agrees
with b*q. Its successor is a concrete b*q+b and is at most b*q'.
Consequently r+b*q is strictly smaller than b*q'. -/
namespace LTF.UD1.MulGap
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open MulOrder (slot point earlier)
open MulCompare (agrees shortGraph)
open AddOrder (history route)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def controls := conj MulOrder.inputs (conj (earlier 141 142) (le 148 141))
private def dataAt := conj (slot 148 149) (le 149 142)
private def context := [point 148,controls]

private def picked : Seq context (slot 148 162) := by
  have h : Seq context (point 148) := Seq.top
  exact align h.first (by decide)

private def precedes : Seq context (imp (mem 148 141) (le 162 142)) := by
  have h : Seq context controls := Seq.top.weak
  have w : Seq context (imp (mem 148 141)
      (all 146 (imp (slot 148 146) (MulOrder.grows 146 142)))) :=
    h.second.first.inst 148 (by decide)
  have r : Seq (mem 148 141::context) (imp (slot 148 162) (MulOrder.grows 162 142)) :=
    (w.weak.mp Seq.top).inst 162 (by decide)
  exact (r.mp picked.weak).first.intro

private def coincides : Seq context (imp (eq 148 141) (le 162 142)) := by
  have h : Seq context controls := Seq.top.weak
  have v := (Seq.mp.liftTree MulOrder.projectPath).mp h.first
  have a : Seq context (point 148) := Seq.top
  have w : Seq context (imp (slot 148 142) (eq 142 162)) := a.second.inst 142 (by decide)
  let Γ := eq 148 141::context
  have c : Seq Γ (eq 148 141) := Seq.top
  have x : Seq Γ (slot 148 142) := by
    have n : Seq (neg (slot 148 142)::Γ) (neg (slot 148 142)) := Seq.top
    exact Seq.raa v.second.second.second.weak.weak (eqMove c.weak n (by decide))
  have b := w.weak.mp x
  have n : Seq (neg (eq 162 142)::Γ) (neg (eq 162 142)) := Seq.top
  have y : Seq Γ (eq 162 142) := Seq.raa (Seq.ax (.refl 162)) (eqMove b.weak n rfl)
  exact y.weak.intro.intro

private def limit : Seq context (le 162 142) := by
  have h : Seq context controls := Seq.top.weak
  have n : Seq (neg (le 162 142)::context) (neg (mem 148 141)) :=
    Seq.deny (precedes.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (coincides.weak.mp (h.second.second.weak.mp n)) Seq.top

private def choose : Rule controls (ex 149 dataAt) := by
  have h : Seq [controls] controls := Seq.top
  have w : Seq [controls] (imp (le 148 141) (ex 162 (point 148))) :=
    h.first.second.second.first.inst 148 (by decide)
  have d : Seq [controls] (ex 149 dataAt) := by
    apply Seq.obtainEx (w.mp h.second.second) _ (fresh (by decide)) (by decide)
    have n : Seq (all 149 (neg dataAt)::context) (all 149 (neg dataAt)) := Seq.top
    exact Seq.deny (Seq.pair picked limit).weak (n.inst 162 (by decide))
  exact d.intro.proof

private def fixed := conj (mem 145 141) (conj shortGraph MulOrder.inputs)
private def nextIndex := conj (succAt 145 148) (le 148 141)

private def successor : Rule fixed (ex 148 nextIndex) := by
  have h : Seq [fixed] fixed := Seq.top
  have n : Seq [fixed] (inductiveAtZero.change 0 145) :=
    Alpha.convert h.second.first.second.first (by decide)
  have w : Seq [fixed] (imp (inductiveAtZero.change 0 145) (ex 5 (succAt 145 5))) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)) 145 (by decide +kernel) (by decide +kernel)
  have s : Seq [fixed] (ex 148 (succAt 145 148)) := Alpha.convert (w.mp n) (by decide)
  have b : Seq [fixed] (imp (inductiveAtZero.change 0 141) (OrbitCover.interval 141)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 141 (by decide)
  have m : Seq [fixed] (imp (mem 145 141) (imp (succAt 145 148) (le 148 141))) :=
    ((b.mp h.second.second.first).second.inst 145 (by decide)).inst 148 (by decide)
  have d : Seq [fixed] (ex 148 nextIndex) := by
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    exact Seq.witness 148 (Seq.pair Seq.top ((m.mp h.first).weak.mp Seq.top))
  exact d.intro.proof

private def joined := [dataAt,nextIndex,fixed]
private def atPrevious := conj (slot 145 162) (history 162 149)

private def readPrevious : Seq joined (ex 162 atPrevious) := by
  have h : Seq joined fixed := Seq.top.weak.weak
  have y : Seq joined nextIndex := Seq.top.weak
  have p : Seq joined dataAt := Seq.top
  have r := ((Seq.mp.liftTree MulOrder.projectPath).mp h.second.second).second.second.first
  have t : Seq joined (imp (mem 145 141) (all 5 (imp (succAt 145 5)
      (all 150 (imp (slot 5 150)
        (ex 162 (conj (slot 145 162) (history 162 150)))))))) := r.inst 145 (by decide)
  have v : Seq joined (imp (succAt 145 148)
      (all 150 (imp (slot 148 150) (ex 162 (conj (slot 145 162) (history 162 150)))))) :=
    (t.mp h.first).inst 148 (by decide)
  have b : Seq joined (imp (slot 148 149) (ex 162 atPrevious)) :=
    (v.mp y.first).inst 149 (by decide)
  exact b.mp p.first

private def readSum : Seq joined (history 143 149) := by
  have h : Seq joined fixed := Seq.top.weak.weak
  have y := (Seq.mp.liftTree MulOrder.projectPath).mp h.second.second
  have b : Seq joined (le 145 141) := Seq.intro (Seq.boom h.first.weak Seq.top)
  have t := (Seq.mp.liftTree MulCompare.derive).mp (Seq.pair (Seq.pair b y) h.second.first)
  have v : Seq joined (imp (slot 145 162) (eq 162 143)) := t.inst 162 (by decide)
  apply Seq.obtainEx readPrevious _ (fresh (by decide)) (by decide)
  have p : Seq (atPrevious::joined) atPrevious := Seq.top
  exact eqMove (v.weak.mp p.first) p.second (by decide)

def stepBound := conj (history 143 149) (le 149 142)

private def within : Rule fixed (ex 149 stepBound) := by
  have h : Seq [fixed] fixed := Seq.top
  have e := (Seq.mp.liftTree successor).mp h
  have b := ((Seq.mp.liftTree MulOrder.finish).mp h.second.second).second
  have d : Seq [fixed] (ex 149 stepBound) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have s : Seq [nextIndex,fixed] nextIndex := Seq.top
    have v := (Seq.mp.liftTree choose).mp (Seq.pair h.second.second.weak (Seq.pair b.weak s.second))
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    have p : Seq joined dataAt := Seq.top
    exact Seq.witness 149 (Seq.pair readSum p.second)
  exact d.intro.proof

def products := conj (mem 145 141) (conj shortGraph MulOrder.graph)
def nextValue : Rule products (ex 149 stepBound) := by
  have h : Seq [products] products := Seq.top
  have e : Seq [products] (ex 160 MulOrder.fields) := h.second.second.second.second
  have n : Seq [products] (inductiveAtZero.change 0 141) :=
    Alpha.convert h.second.second.second.first (by decide)
  have d : Seq [products] (ex 149 stepBound) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have v : Seq [MulOrder.fields,products] fixed :=
      Seq.pair h.first.weak (Seq.pair h.second.first.weak (Seq.pair n.weak Seq.top))
    exact (Seq.mp.liftTree within).mp v
  exact d.intro.proof

private def leftSum := ex 165 (route 165 139 143 151)
private def first : Rule (AddBlocks.add 139 143 151) leftSum := by
  have d : Seq [] (imp (AddBlocks.add 139 143 151) leftSum) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 141 AddBlocks.first)) 143 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def sums := conj AddGap.table (conj (mem 139 140)
  (conj leftSum (history 143 149)))
private def gap : Rule sums (mem 151 149) := by
  have d : Seq [] (imp sums (mem 151 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 141 AddGap.gap)) 143 (by decide +kernel) (by decide +kernel)
  exact d.proof

private def path := conj (inductiveAtZero.change 0 142)
  (conj (mem 151 149) (le 149 142))

private def upper : Rule path (mem 151 142) := by
  have h : Seq [path] path := Seq.top
  have t : Seq [path] (imp (inductiveAtZero.change 0 142) (transitive 142)) :=
    (Seq.mp.liftTree AddOrder.trans).inst 142 (by decide)
  have b : Seq [path] (imp (mem 149 142) (all 2 (imp (mem 2 149) (mem 2 142)))) :=
    (t.mp h.first).inst 149 (by decide)
  have r : Seq [mem 149 142,path] (imp (mem 151 149) (mem 151 142)) :=
    (b.weak.mp Seq.top).inst 151 (by decide)
  have n : Seq [neg (mem 151 142),path] (neg (mem 149 142)) :=
    Seq.deny ((r.intro.weak.weak.mp Seq.top).mp h.second.first.weak.weak) Seq.top.weak
  have d : Seq [path] (mem 151 142) :=
    Seq.raa (eqMove (h.second.second.weak.mp n) h.second.first.weak rfl) Seq.top
  exact d.intro.proof

def situation := conj addLaw (conj (mem 139 140) (conj (mem 145 141)
  (conj shortGraph (conj MulOrder.graph (AddBlocks.add 139 143 151)))))

def derive : Rule situation (mem 151 142) := by
  have h : Seq [situation] situation := Seq.top
  have y := h.second.second
  have m := y.second.second.first
  have n : Seq [situation] (inductiveAtZero.change 0 140) := Alpha.convert m.first (by decide)
  have t := (Seq.mp.liftTree AddBlocks.table).mp (Seq.pair h.first n)
  have e := (Seq.mp.liftTree nextValue).mp (Seq.pair y.first (Seq.pair y.second.first m))
  have a := (Seq.mp.liftTree first).mp y.second.second.second
  have b := (Seq.mp.liftTree MulOrder.lastNatural).mp m
  have d : Seq [situation] (mem 151 142) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have w : Seq [stepBound,situation] stepBound := Seq.top
    have s : Seq [stepBound,situation] sums :=
      Seq.pair t.weak (Seq.pair h.second.first.weak (Seq.pair a.weak w.first))
    have g := (Seq.mp.liftTree gap).mp s
    exact (Seq.mp.liftTree upper).mp (Seq.pair b.weak (Seq.pair g w.second))
  exact d.intro.proof

#print axioms nextValue
#print axioms derive

end LTF.UD1.MulGap
