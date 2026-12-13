import LTF.UD1.Inst
import LTF.UD1.AddOrder

/-! Compare all earlier values with the endpoint of one multiplication
history. The comparison is strict when the common multiplicand is positive. -/
namespace LTF.UD1.MulOrder
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open OpenB (read)
open Statement (inductiveAtZero)
open AddOrder (trans)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

def graph := read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)
def atIndex (f i a : Fin 164) := read (B.ArithGraph.entry f i a)
abbrev slot := atIndex 160
def point (i : Fin 163) :=
  conj (read (B.ArithGraph.entry (160 : Fin 163) i 162))
    (all 163 (imp (slot i.castSucc 163) (eq 163 162)))
private def totalAt := read (B.ArithGraph.totalSingle (160 : Fin 161) 141)
private def start := conj (vacuous 161)
  (conj (read (B.ArithGraph.entry (160 : Fin 163) 161 162)) (vacuous 162))
private def steps := read (B.ArithGraph.steps
  (fun w a b => B.ArithGraph.addition a w b) (140 : Fin 161) 141 160)
private def last := read (B.ArithGraph.entry (160 : Fin 161) 141 142)
def fields := conj (read (B.ArithGraph.pairsOnly (160 : Fin 161) 141))
  (conj totalAt (conj (ex 161 (ex 162 start)) (conj steps last)))

def grows (a b : Nat) := conj (le a b) (imp (pos 140) (mem a b))
def earlier (i b : Nat) := all 145 (imp (mem 145 i)
  (all 146 (imp (slot 145 146) (grows 146 b))))
def estimate (i b : Nat) := conj (inductiveAtZero.change 0 b) (earlier i b)
private def progress (i : Fin 164) := imp (le i.val 141)
  (all 150 (imp (slot i 150) (estimate i.val 150)))
def inputs := conj (inductiveAtZero.change 0 141) fields

def head (f : Fin 164) := all 4 (imp (vacuous 4)
  (all 150 (imp (atIndex f 4 150) (vacuous 150))))
def previousAt (f : Fin 164) (a b : Fin 164) :=
  conj (atIndex f 4 a) (AddOrder.history a.castSucc.castSucc.castSucc.castSucc.castSucc
    b.castSucc.castSucc.castSucc.castSucc.castSucc)
def retreat (f : Fin 164) (y : Nat) := all 4 (imp (mem 4 y) (all 5 (imp (succAt 4 5)
  (all 150 (imp (atIndex f 5 150) (ex 162 (previousAt f 162 150)))))))
def pathAt (f y z : Fin 164) := conj (inductiveAtZero.change 0 y.val)
  (conj (head f) (conj (retreat f y.val) (atIndex f y z)))

private def baseEntry := conj (slot 4 161) (vacuous 161)
private def zeroAt : Rule (conj (vacuous 4) inputs) (ex 161 baseEntry) := by
  let H := conj (vacuous 4) inputs
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 161 baseEntry) := by
    apply Seq.obtainEx h.second.second.second.second.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [start,ex 162 start,H]
    have a : Seq Γ start := Seq.top
    have e : Seq Γ (imp (vacuous 161) (imp (vacuous 4) (eq 161 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 161 (by decide)
    have p : Seq Γ (read (B.ArithGraph.entry (160 : Fin 163) 4 162)) :=
      eqMove ((e.mp a.first).mp h.first.weak.weak) a.second.first (by decide)
    have y : Seq Γ (slot 4 162) := align p (by decide)
    have n : Seq (all 161 (neg baseEntry)::Γ) (all 161 (neg baseEntry)) := Seq.top
    exact Seq.deny (Seq.pair y a.second.second).weak (n.inst 162 (by decide))
  exact d.intro.proof

private def firstZero : Rule inputs (head 160) := by
  let Γ := [slot 4 150,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak
  have p : Seq Γ (slot 4 150) := Seq.top
  have b : Seq Γ (imp (inductiveAtZero.change 0 141) (OrbitCover.interval 141)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 141 (by decide)
  have t : Seq Γ (imp (vacuous 4) (le 4 141)) := (b.mp h.first).first.inst 4 (by decide)
  have w : Seq Γ (imp (le 4 141) (ex 162 (point 4))) := h.second.second.first.inst 4 (by decide)
  have y := (Seq.mp.liftTree zeroAt).mp (Seq.pair v h)
  have d : Seq Γ (vacuous 150) := by
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (w.mp (t.mp v)).weak _ (fresh (by decide)) (by decide)
    let Δ := point 4::baseEntry::Γ
    have a : Seq Δ (point 4) := Seq.top
    have x : Seq Δ baseEntry := Seq.top.weak
    have f : Seq Δ (imp (slot 4 161) (eq 161 162)) := a.second.inst 161 (by decide)
    have g : Seq Δ (imp (slot 4 150) (eq 150 162)) := a.second.inst 150 (by decide)
    have z : Seq Δ (vacuous 162) := eqMove (f.mp x.first) x.second (by decide)
    have n : Seq (neg (vacuous 150)::Δ) (neg (vacuous 150)) := Seq.top
    exact Seq.raa z.weak (eqMove (g.mp p.weak.weak).weak n (by decide))
  have r := Seq.gen 150 d.intro (fresh (by decide))
  exact (Seq.gen 4 r.intro (fresh (by decide))).intro.proof

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [slot 4 150,le 4 141,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree firstZero).mp h).spec.mp v
  have n : Seq Γ (imp (vacuous 150) (inductiveAtZero.change 0 150)) :=
    (Seq.mp.liftTree Induction.natBase).inst 150 (by decide)
  have d : Seq Γ (neg (mem 145 4)) := v.inst 145 (by decide)
  have y : Seq Γ (earlier 4 150) := by
    apply Seq.gen 145 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.boom Seq.top d.weak
  have r := Seq.gen 150 (Seq.pair (n.mp (a.spec.mp Seq.top)) y).intro (fresh (by decide))
  exact (Seq.gen 4 r.intro.intro (fresh (by decide))).intro.proof

private def dataAt (y : Nat) := conj (inductiveAtZero.change 0 y) (conj (le 5 y) (succAt 4 5))
def lowerIndex : Rule (dataAt 141) (mem 4 141) := by
  have h : Seq [dataAt 140] (dataAt 140) := Seq.top
  have d := AddOrder.lowerIndex h.first h.second.first h.second.second
  have r : Seq [] (imp (dataAt 141) (mem 4 141)) :=
    (Seq.mp.liftTree (Tree.generalize 140 d.intro.proof)).inst 141 (by decide)
  exact r.proof

private def localData := [slot 5 150,succAt 4 5,mem 4 141,inputs]
private def q (x : Fin 165) := read (B.ArithGraph.entry (160 : Fin 165) 5 x)
private def plusAt (x z : Fin 165) := read (B.ArithGraph.addition x 140 z)
private def link (i : Fin 164) := all 164 (imp (q 164) (plusAt i.castSucc 164))
private def stepAt := all 162 (imp (succAt 4 162) (all 163 (imp (slot 4 163)
  (all 164 (imp (read (B.ArithGraph.entry (160 : Fin 165) 162 164)) (plusAt 163 164))))))

private def startStep : Seq localData stepAt := by
  have h : Seq localData inputs := Seq.top.weak.weak.weak
  have v : Seq localData (imp (mem 4 141) stepAt) :=
    h.second.second.second.second.first.inst 4 (by decide)
  exact v.mp Seq.top.weak.weak

private def nextIndex : Seq localData (all 163 (imp (slot 4 163) (link 163))) := by
  have s : Seq localData (succAt 4 5) := Seq.top.weak
  have w : Seq localData (imp (succAt 4 5) (all 163 (imp (slot 4 163) (link 163)))) :=
    startStep.inst 5 (by decide)
  exact w.mp s

private def inputValue : Seq (point 4::localData) (link 162) := by
  have p : Seq (point 4::localData) (point 4) := Seq.top
  have b : Seq (point 4::localData) (slot 4 162) := align p.first (by decide)
  have u : Seq localData (imp (slot 4 162) (link 162)) := Inst.atName nextIndex 162 (by decide) (by decide +kernel)
  exact u.weak.mp b

private def transition : Seq (point 4::localData) AddOrder.graph := by
  have a : Seq localData (slot 5 150) := Seq.top
  have j : Seq (point 4::localData) (imp (q 150) (plusAt 162 150)) :=
    Inst.atName inputValue 150 (by decide) (by decide +kernel)
  exact j.mp (align a.weak (by decide))

private def atStep := all 4 (imp (mem 4 141) (all 5 (imp (succAt 4 5)
  (all 150 (imp (slot 5 150) (ex 162 (conj (point 4) AddOrder.graph)))))))

private def move : Rule inputs atStep := by
  have h : Seq localData inputs := Seq.top.weak.weak.weak
  have i : Seq localData (mem 4 141) := Seq.top.weak.weak
  have w : Seq localData (imp (le 4 141) (ex 162 (point 4))) :=
    h.second.second.first.inst 4 (by decide)
  have v : Seq localData (ex 162 (conj (point 4) AddOrder.graph)) := by
    apply Seq.obtainEx (w.mp (Seq.intro (Seq.boom i.weak Seq.top))) _ (fresh (by decide)) (by decide)
    exact Seq.witness 162 (Seq.pair Seq.top transition)
  have j := Seq.gen 150 v.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

private def stepRule : Rule inputs (retreat 160 141) := by
  have h : Seq localData inputs := Seq.top.weak.weak.weak
  have w := ((Seq.mp.liftTree move).mp h).spec.mp Seq.top.weak.weak
  have e := (w.spec.mp Seq.top.weak).spec.mp Seq.top
  have d : Seq localData (ex 162 (previousAt 160 162 150)) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    let H := conj (point 4) AddOrder.graph
    have a : Seq (H::localData) H := Seq.top
    have u : Seq (H::localData) (slot 4 162) := align a.first.first (by decide)
    exact Seq.witness 162 (Seq.pair u ((Seq.mp.liftTree AddOrder.extract).mp a.second))
  have j := Seq.gen 150 d.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

def projectPath : Rule inputs (pathAt 160 141 142) := by
  have h : Seq [inputs] inputs := Seq.top
  have s := (Seq.mp.liftTree firstZero).mp h
  have t := (Seq.mp.liftTree stepRule).mp h
  have v : Seq [inputs] (slot 141 142) :=
    align h.second.second.second.second.second (by decide)
  exact (Seq.pair h.first (Seq.pair s (Seq.pair t v))).intro.proof

def extract : Rule graph (ex 160 (pathAt 160 141 142)) := by
  have h : Seq [graph] graph := Seq.top
  have e : Seq [graph] (ex 160 fields) := h.second.second
  have n : Seq [graph] (inductiveAtZero.change 0 141) := align h.second.first (by decide)
  have d : Seq [graph] (ex 160 (pathAt 160 141 142)) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    exact Seq.witness 160 ((Seq.mp.liftTree projectPath).mp (Seq.pair n.weak Seq.top))
  exact d.intro.proof

private def path := conj (le 146 162) (AddOrder.lower 140 150)

private def strict : Rule path (imp (mem 162 150) (mem 146 150)) := by
  let Γ := [mem 162 150,path]
  have h : Seq Γ path := Seq.top.weak
  have b : Seq Γ (mem 162 150) := Seq.top
  have t : Seq Γ (imp (inductiveAtZero.change 0 150) (transitive 150)) :=
    (Seq.mp.liftTree trans).inst 150 (by decide)
  have u : Seq Γ (imp (mem 162 150) (all 2 (imp (mem 2 162) (mem 2 150)))) :=
    (t.mp h.second.first).inst 162 (by decide)
  have v : Seq Γ (imp (mem 146 162) (mem 146 150)) := (u.mp b).inst 146 (by decide)
  have d : Seq Γ (mem 146 150) := by
    have n : Seq (neg (mem 146 150)::Γ) (neg (mem 146 162)) :=
      Seq.deny (v.weak.weak.mp Seq.top) Seq.top.weak
    have k : Seq (neg (mem 146 150)::Γ) (neg (mem 146 150)) := Seq.top
    exact Seq.raa b.weak (eqMove (h.first.weak.mp n) k rfl)
  exact d.intro.intro.proof

private def chain : Rule path (grows 146 150) := by
  have h : Seq [path] path := Seq.top
  have t := (Seq.mp.liftTree strict).mp h
  have b : Seq [path] (le 146 150) := by
    apply Seq.intro
    have n : Seq [neg (mem 146 150),path] (neg (mem 162 150)) :=
      Seq.deny (t.weak.weak.mp Seq.top) Seq.top.weak
    have e := h.second.second.first.weak.mp n
    have r : Seq [neg (mem 146 150),path] (le 146 150) := eqMove e h.first.weak (by decide)
    exact r.mp Seq.top
  have w : Seq [path] (imp (pos 140) (mem 146 150)) :=
    Seq.intro (t.weak.mp (h.second.second.second.weak.mp Seq.top))
  exact (Seq.pair b w).intro.proof

private def context := [slot 5 150,le 5 141,succAt 4 5,progress 4,inputs]

private def below : Seq context (mem 4 141) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  exact (Seq.mp.liftTree lowerIndex).mp
    (Seq.pair h.first (Seq.pair Seq.top.weak Seq.top.weak.weak))

private def priorData := conj (point 4) AddOrder.graph
private def prior : Seq (priorData::context) (earlier 4 162) := by
  have p : Seq context (progress 4) := Seq.top.weak.weak.weak
  have t : Seq context (le 4 141) := Seq.intro (Seq.boom below.weak Seq.top)
  have c : Seq context (imp (slot 4 162) (estimate 4 162)) := (p.mp t).inst 162 (by decide)
  have a : Seq (priorData::context) (point 4) := (Seq.top (p := priorData)).first
  exact (c.weak.mp (align a.first (by decide))).second

private def previous := slot 145 146::mem 145 5::priorData::context

private def before : Seq previous (le 146 162) := by
  have h : Seq (priorData::context) (point 4) := (Seq.top (p := priorData)).first
  have p : Seq previous (slot 145 146) := Seq.top
  have s : Seq context (succAt 4 5) := Seq.top.weak.weak
  have w : Seq context (iff (mem 145 5) (le 145 4)) := s.inst 145 (by decide)
  have y : Seq previous (le 145 4) := w.first.weak.weak.weak.mp Seq.top.weak
  have u : Seq (priorData::context) (imp (slot 4 146) (eq 146 162)) :=
    h.second.inst 146 (by decide)
  have r : Seq (mem 145 4::previous) (le 146 162) :=
    ((prior.spec.weak.weak.weak.mp Seq.top).spec.mp p.weak).first
  have n : Seq (neg (le 146 162)::previous) (neg (mem 145 4)) :=
    Seq.deny (r.intro.weak.weak.mp Seq.top) Seq.top.weak
  have v : Seq (neg (le 146 162)::previous) (slot 4 146) :=
    eqMove (y.weak.mp n) p.weak (by decide)
  have e : Seq (neg (le 146 162)::previous) (le 146 162) := (u.weak.weak.weak.mp v).weak.intro
  exact Seq.raa e Seq.top

private def successor : Rule inputs (Induction.step (progress 0)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have w := ((Seq.mp.liftTree move).mp h).spec.mp below
  have e := (w.spec.mp Seq.top.weak.weak).spec.mp Seq.top
  have y : Seq context (estimate 5 150) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq (priorData::context) priorData := Seq.top
    have b := (Seq.mp.liftTree AddOrder.derive).mp a.second
    have v : Seq previous (grows 146 150) :=
      (Seq.mp.liftTree chain).mp (Seq.pair before b.weak.weak)
    have r := Seq.gen 146 v.intro (fresh (by decide))
    exact Seq.pair b.first (Seq.gen 145 r.intro (fresh (by decide)))
  have j := Seq.gen 150 y.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.unrestricted (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have b := (Seq.mp.liftTree successor).mp h
  have a := (Seq.mp.liftTree firstValue).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

def finish : Rule inputs (estimate 141 142) := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 141) (progress 141)) :=
    ((Seq.mp.liftTree along).mp h).inst 141 (by decide)
  have u := (p.mp h.first).mp (Seq.intro (Seq.ax (.refl 141)))
  have w : Seq [inputs] (imp (slot 141 142) (estimate 141 142)) := u.inst 142 (by decide)
  exact (w.mp (align h.second.second.second.second.second (by decide))).intro.proof

def increasing := ex 160 (conj fields (earlier 141 142))

def lastNatural : Rule graph (inductiveAtZero.change 0 142) := by
  have h : Seq [graph] graph := Seq.top
  have e : Seq [graph] (ex 160 fields) := h.second.second
  have n : Seq [graph] (inductiveAtZero.change 0 141) := align h.second.first (by decide)
  have d : Seq [graph] (inductiveAtZero.change 0 142) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree finish).mp (Seq.pair n.weak Seq.top)).first
  exact d.intro.proof

def derive : Rule graph increasing := by
  have h : Seq [graph] graph := Seq.top
  have e : Seq [graph] (ex 160 fields) := h.second.second
  have n : Seq [graph] (inductiveAtZero.change 0 141) := align h.second.first (by decide)
  have d : Seq [graph] increasing := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have u : Seq [fields,graph] fields := Seq.top
    have t := (Seq.mp.liftTree finish).mp (Seq.pair n.weak u)
    exact Seq.witness 160 (Seq.pair u t.second)
  exact d.intro.proof

def entries := all 145 (imp (mem 145 141)
  (ex 146 (conj (slot 145 146) (grows 146 142))))

private def choose : Rule (conj fields (earlier 141 142)) entries := by
  let H := conj fields (earlier 141 142)
  let Γ := [mem 145 141,H]
  have h : Seq Γ H := Seq.top.weak
  have i : Seq Γ (mem 145 141) := Seq.top
  have a : Seq Γ (imp (le 145 141) (ex 162 (point 145))) :=
    h.first.second.first.inst 145 (by decide)
  have e := a.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have b : Seq Γ (imp (slot 145 162) (grows 162 142)) :=
    (h.second.spec.mp i).inst 162 (by decide)
  let t := conj (slot 145 146) (grows 146 142)
  have d : Seq Γ (ex 146 t) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have p : Seq (point 145::Γ) (point 145) := Seq.top
    have w : Seq (point 145::Γ) (slot 145 162) := align p.first (by decide)
    apply Seq.deny (Seq.pair w (b.weak.mp w)).weak
    have n : Seq (all 146 (neg t)::point 145::Γ) (all 146 (neg t)) := Seq.top
    exact n.inst 162 (by decide)
  exact (Seq.gen 145 d.intro (fresh (by decide))).intro.proof

/-- Every earlier position admits a comparable entry of this very graph. -/
def supply : Rule graph (ex 160 (conj (conj fields (earlier 141 142)) entries)) :=
  cut derive (Stage.liftEx 160 (keep choose))

#print axioms extract
#print axioms lastNatural
#print axioms supply
#print axioms along
#print axioms derive

end LTF.UD1.MulOrder
