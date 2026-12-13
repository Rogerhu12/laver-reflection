import LTF.U1.Readout

/-! Internal order properties of the graph of addition. Fix a history
at the eventual right argument, and induct along that very history.
No restriction operation on histories is needed. The outer names are
chosen so the graph is literally the inner graph of a multiplication step. -/
namespace LTF.UD1.AddOrder
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open OpenB (read)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

def trans : Tree (Induction.result (transitive 0)) := by
  have b : Seq [] (Induction.base (transitive 0)) := by
    change Seq [] (all 4 (imp (vacuous 4) (transitive 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 1 _ (fresh (by decide))
    have h : Seq [vacuous 4] (neg (mem 1 4)) :=
      (Seq.top (p:=vacuous 4)).inst 1 (by decide)
    exact Seq.intro (Seq.boom Seq.top h.weak)
  have s : Seq [] (Induction.step (transitive 0)) := by
    change Seq [] (all 4 (imp (transitive 4) (all 5 (imp (succAt 4 5) (transitive 5)))))
    have t := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
    have d : Seq [] (imp (transitive 4) (imp (succAt 4 5)
        (conj (transitive 5) (mem 4 5)))) :=
      ((Seq.mp.liftTree t).inst 4 (by decide)).inst 5 (by decide)
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    exact ((d.weak.mp Seq.top).weak.mp Seq.top).first
  exact Tree.mp (Tree.mp (Induction.unrestricted (transitive 0)
    ⟨by decide,by decide,by decide,by decide⟩) b.proof) s.proof

def graph := read (B.ArithGraph.addition (162 : Fin 165) 140 150)
def atIndex (f i a : Fin 169) := read (B.ArithGraph.entry f i a)
private abbrev slot := atIndex 165
private def point (i : Fin 168) :=
  conj (read (B.ArithGraph.entry (165 : Fin 168) i 167))
    (all 168 (imp (slot i.castSucc 168) (eq 168 167)))
private def totalAt := read (B.ArithGraph.totalSingle (165 : Fin 166) 140)
private def start := conj (vacuous 166)
  (conj (read (B.ArithGraph.entry (165 : Fin 168) 166 167)) (eq 162 167))
private def steps := read (B.ArithGraph.steps
  (fun _ a b => B.ArithGraph.successor a b) (162 : Fin 166) 140 165)
private def last := read (B.ArithGraph.entry (165 : Fin 166) 140 150)
private def fields := conj (read (B.ArithGraph.pairsOnly (165 : Fin 166) 140))
  (conj totalAt (conj (ex 166 (ex 167 start)) (conj steps last)))

def seedAt (f : Fin 169) (x y : Nat) := all 4 (imp (vacuous 4) (imp (le 4 y)
  (all 151 (imp (atIndex f 4 151) (eq x 151)))))
def previous (f a b : Fin 169) := conj (atIndex f 4 a) (succAt a.val b.val)
def retreatAt (f : Fin 169) (y : Nat) := all 4 (imp (mem 4 y) (all 5 (imp (succAt 4 5)
  (all 151 (imp (atIndex f 5 151) (ex 167 (previous f 167 151)))))))
def route (f x y z : Fin 169) := conj (conj (inductiveAtZero.change 0 y.val)
    (inductiveAtZero.change 0 x.val))
  (conj (seedAt f x.val y.val) (conj (retreatAt f y.val) (atIndex f y z)))

abbrev seed (f : Fin 169) (x : Nat) := seedAt f x 140
abbrev retreat (f : Fin 169) := retreatAt f 140
abbrev path (f x y : Fin 169) := route f x 140 y
abbrev history (x y : Fin 169) := ex 165 (path 165 x y)

private def full := conj (conj (inductiveAtZero.change 0 140)
  (inductiveAtZero.change 0 162)) fields

private def startAt : Rule (conj (vacuous 4) full) (slot 4 162) := by
  let H := conj (vacuous 4) full
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (slot 4 162) := by
    apply Seq.obtainEx h.second.second.second.second.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [start,ex 167 start,H]
    have a : Seq Γ start := Seq.top
    have e : Seq Γ (imp (vacuous 166) (imp (vacuous 4) (eq 166 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 166 (by decide)
    have p : Seq Γ (read (B.ArithGraph.entry (165 : Fin 168) 4 167)) :=
      eqMove ((e.mp a.first).mp h.first.weak.weak) a.second.first (by decide)
    have y : Seq Γ (slot 4 167) := align p (by decide)
    have n : Seq (neg (slot 4 162)::Γ) (neg (slot 4 162)) := Seq.top
    exact Seq.raa y.weak (eqMove a.second.second.weak n (by decide))
  exact d.intro.proof

private def startRule : Rule full (seed 165 162) := by
  let Γ := [slot 4 151,le 4 140,vacuous 4,full]
  have h : Seq Γ full := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have p : Seq Γ (slot 4 151) := Seq.top
  have w : Seq Γ (imp (le 4 140) (ex 167 (point 4))) := h.second.second.first.inst 4 (by decide)
  have b := (Seq.mp.liftTree startAt).mp (Seq.pair v h)
  have e : Seq Γ (eq 162 151) := by
    apply Seq.obtainEx (w.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    have a : Seq (point 4::Γ) (point 4) := Seq.top
    have u : Seq (point 4::Γ) (imp (slot 4 162) (eq 162 167)) := a.second.inst 162 (by decide)
    have z : Seq (point 4::Γ) (imp (slot 4 151) (eq 151 167)) := a.second.inst 151 (by decide)
    have n : Seq (neg (eq 162 151)::point 4::Γ) (neg (eq 162 151)) := Seq.top
    exact Seq.raa (u.mp b.weak).weak (eqMove (z.mp p.weak).weak n rfl)
  have k := Seq.gen 151 e.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

private def localData := [slot 5 151,succAt 4 5,mem 4 140,full]

private def transition : Seq (point 4::localData) (succAt 167 151) := by
  let Γ := point 4::localData
  have h : Seq localData full := Seq.top.weak.weak.weak
  have a : Seq localData (slot 5 151) := Seq.top
  have s : Seq localData (succAt 4 5) := Seq.top.weak
  have p : Seq Γ (point 4) := Seq.top
  have b : Seq Γ (slot 4 167) := align p.first (by decide)
  let q (x : Fin 170) := read (B.ArithGraph.entry (165 : Fin 170) 5 x)
  let link (i : Fin 169) := all 169 (imp (q 169) (succAt i.val 169))
  have v : Seq localData (imp (mem 4 140)
      (all 167 (imp (succAt 4 167)
        (all 168 (imp (slot 4 168) (all 169 (imp
          (read (B.ArithGraph.entry (165 : Fin 170) 167 169)) (succAt 168 169)))))))) :=
    h.second.second.second.second.first.inst 4 (by decide)
  have w : Seq localData (imp (succAt 4 5) (all 168 (imp (slot 4 168) (link 168)))) :=
    (v.mp Seq.top.weak.weak).inst 5 (by decide)
  have u : Seq localData (imp (slot 4 167) (link 167)) := (w.mp s).inst 167 (by decide)
  have j : Seq Γ (imp (q 151) (succAt 167 151)) := (u.weak.mp b).inst 151 (by decide)
  exact j.mp (align a.weak (by decide))

private def stepRule : Rule full (retreat 165) := by
  have h : Seq localData full := Seq.top.weak.weak.weak
  have i : Seq localData (mem 4 140) := Seq.top.weak.weak
  have w : Seq localData (imp (le 4 140) (ex 167 (point 4))) :=
    h.second.second.first.inst 4 (by decide)
  have v : Seq localData (ex 167 (previous 165 167 151)) := by
    apply Seq.obtainEx (w.mp (Seq.intro (Seq.boom i.weak Seq.top))) _ (fresh (by decide)) (by decide)
    have a : Seq (point 4::localData) (point 4) := Seq.top
    exact Seq.witness 167 (Seq.pair (align a.first (by decide)) transition)
  have j := Seq.gen 151 v.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

private def projectPath : Rule full (path 165 162 150) := by
  have h : Seq [full] full := Seq.top
  have s := (Seq.mp.liftTree startRule).mp h
  have t := (Seq.mp.liftTree stepRule).mp h
  have v : Seq [full] (slot 140 150) :=
    align h.second.second.second.second.second (by decide)
  exact (Seq.pair h.first (Seq.pair s (Seq.pair t v))).intro.proof

def extract : Rule graph (history 162 150) := by
  have h : Seq [graph] graph := Seq.top
  have e : Seq [graph] (ex 165 fields) := h.second.second
  have n : Seq [graph] (inductiveAtZero.change 0 140) := align h.second.first (by decide)
  have m : Seq [graph] (inductiveAtZero.change 0 162) := align h.first (by decide)
  have d : Seq [graph] (history 162 150) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    exact Seq.witness 165 ((Seq.mp.liftTree projectPath).mp
      (Seq.pair (Seq.pair n.weak m.weak) Seq.top))
  exact d.intro.proof

def lowerIndex {Γ : List Formula} (n : Seq Γ (inductiveAtZero.change 0 140))
    (u : Seq Γ (le 5 140)) (s : Seq Γ (succAt 4 5)) : Seq Γ (mem 4 140) := by
  have b : Seq Γ (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have e := b.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have t : Seq Γ (imp (inductiveAtZero.change 0 140) (transitive 140)) :=
    (Seq.mp.liftTree trans).inst 140 (by decide)
  have a : Seq Γ (imp (mem 5 140) (all 2 (imp (mem 2 5) (mem 2 140)))) :=
    (t.mp n).inst 5 (by decide)
  have r : Seq (mem 5 140::Γ) (imp (mem 4 5) (mem 4 140)) :=
    (a.weak.mp Seq.top).inst 4 (by decide)
  have w : Seq (neg (mem 4 140)::Γ) (neg (mem 5 140)) :=
    Seq.deny ((r.intro.weak.weak.mp Seq.top).mp e.weak.weak) Seq.top.weak
  exact Seq.raa (eqMove (u.weak.mp w) e.weak rfl) Seq.top

def lower (i x : Nat) := conj (inductiveAtZero.change 0 x)
  (conj (le 162 x) (imp (pos i) (mem 162 x)))
private def progress (i : Fin 169) := imp (le i.val 140)
  (all 151 (imp (slot i 151) (lower i.val 151)))

private abbrev inputs := path 165 162 150

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [slot 4 151,le 4 140,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have p : Seq Γ (slot 4 151) := Seq.top
  have e := ((h.second.first.spec.mp v).mp Seq.top.weak).spec.mp p
  have c : Seq Γ (imp (pos 4) (mem 162 151)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have a : Seq Γ (neg (mem 157 4)) := v.inst 157 (by decide)
    exact Seq.boom Seq.top.second a.weak.weak
  have y : Seq Γ (lower 4 151) := Seq.pair (eqMove (x := 162) (y := 151) (p := inductiveAtZero.change 0 162) e h.first.second (by decide))
    (Seq.pair e.weak.intro c)
  have k := Seq.gen 151 y.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

private def context := [slot 5 151,le 5 140,succAt 4 5,progress 4,inputs]

private def below : Seq context (mem 4 140) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  exact lowerIndex h.first.first Seq.top.weak Seq.top.weak.weak

private def successor : Rule inputs (Induction.step (progress 0)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (progress 4) := Seq.top.weak.weak.weak
  have e := ((h.second.second.first.spec.mp below).spec.mp Seq.top.weak.weak).spec.mp Seq.top
  have t : Seq context (le 4 140) := Seq.intro (Seq.boom below.weak Seq.top)
  have c : Seq context (imp (slot 4 167) (lower 4 167)) := (p.mp t).inst 167 (by decide)
  have y : Seq context (lower 5 151) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq (previous 165 167 151::context) (previous 165 167 151) := Seq.top
    have b : Seq (previous 165 167 151::context) (iff (mem 162 151) (le 162 167)) :=
      a.second.inst 162 (by decide)
    have v := c.weak.mp a.first
    have y := b.second.mp v.second.first
    have k : Seq (previous 165 167 151::context) (imp (inductiveAtZero.change 0 167)
        (all 5 (imp (succAt 167 5) (inductiveAtZero.change 0 5)))) :=
      (Seq.mp.liftTree Induction.natStep).inst 167 (by decide)
    have r : Seq (previous 165 167 151::context)
        (imp (succAt 167 151) (inductiveAtZero.change 0 151)) :=
      (k.mp v.first).inst 151 (by decide)
    exact Seq.pair (r.mp a.second)
      (Seq.pair (Seq.intro (Seq.boom y.weak Seq.top)) (Seq.intro y.weak))
  have j := Seq.gen 151 y.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.unrestricted (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have a := (Seq.mp.liftTree firstValue).mp h
  have b := (Seq.mp.liftTree successor).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

private def finish : Rule inputs (lower 140 150) := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 140) (progress 140)) :=
    ((Seq.mp.liftTree along).mp h).inst 140 (by decide)
  have u := (p.mp h.first.first).mp (Seq.intro (Seq.ax (.refl 140)))
  have w : Seq [inputs] (imp (slot 140 150) (lower 140 150)) := u.inst 150 (by decide)
  exact (w.mp h.second.second.second).intro.proof

def derive : Rule graph (lower 140 150) :=
  cut extract (forgetOne 165 (by decide) finish)

def plus : Tree (all 162 (all 140 (all 150 (imp graph (lower 140 150))))) :=
  Tree.generalize 162 (Tree.generalize 140 (Tree.generalize 150 derive))

#print axioms derive
#print axioms plus

end LTF.UD1.AddOrder
