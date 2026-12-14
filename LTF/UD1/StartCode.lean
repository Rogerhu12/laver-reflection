import LTF.UD1.Inst
import LTF.UD1.PackingPrefix

/-! The empty prefix has code zero. For the bound, extract the value
of an actual B exponentiation graph at the empty index, using its start
clause and its endpoint uniqueness clause. -/
namespace LTF.UD1.StartCode
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic LTF.UD1.PackingPrefix
open OpenB (read)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def uq := read (B.ArithGraph.totalSingle (160 : Fin 161) 139)
private def endAt := read (B.ArithGraph.entry (160 : Fin 161) 139 136)
private def value (x : Fin 164) := read (B.ArithGraph.entry (160 : Fin 164) 139 x)
private def item := conj (read (B.ArithGraph.entry (160 : Fin 163) 139 162))
  (all 163 (imp (value 163) (eq 163 162)))

private def lastValue : Rule (conj uq endAt) (all 150 (imp (value 150) (eq 150 136))) := by
  let H := conj uq endAt
  let Γ := [value 150,H]
  have h : Seq Γ H := Seq.top.weak
  have v : Seq Γ (value 150) := Seq.top
  have e : Seq Γ (value 136) := Alpha.convert h.second (by decide)
  have u : Seq Γ (imp (imp (neg (mem 139 139)) (eq 139 139)) (ex 162 item)) :=
    h.first.inst 139 (by decide)
  have d : Seq Γ (eq 150 136) := by
    apply Seq.obtainEx (u.mp (Seq.intro (Seq.ax (.refl 139)))) _ (fresh (by decide)) (by decide)
    have a : Seq (item::Γ) item := Seq.top
    have x : Seq (item::Γ) (imp (value 150) (eq 150 162)) := a.second.inst 150 (by decide)
    have y : Seq (item::Γ) (imp (value 136) (eq 136 162)) := a.second.inst 136 (by decide)
    let Δ := neg (eq 150 136)::item::Γ
    have n : Seq Δ (neg (eq 150 136)) := Seq.top
    exact Seq.raa (x.mp v.weak).weak (eqMove (y.mp e.weak).weak n rfl)
  exact (Seq.gen 150 d.intro (fresh (by decide))).intro.proof

private def oneAt (x : Fin 164) := read (B.ArithGraph.numeral 1 x)
private def atZero := conj (vacuous 161)
  (conj (read (B.ArithGraph.entry (160 : Fin 163) 161 162)) (oneAt 162))
private def scan := conj (ex 161 (ex 162 atZero)) (conj uq endAt)

private def fields := conj (read (B.ArithGraph.pairsOnly (160 : Fin 161) 139))
  (conj uq (conj (ex 161 (ex 162 atZero))
    (conj (read (B.ArithGraph.steps (fun w a b => B.ArithGraph.multiplication a w b)
      (134 : Fin 161) 139 160)) endAt)))

private def extract : Rule power (ex 160 scan) := by
  have h : Seq [power] power := Seq.top
  have e : Seq [power] (ex 160 fields) := h.second.second
  have d : Seq [power] (ex 160 scan) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq [fields,power] fields := Seq.top
    exact Seq.witness 160 (Seq.pair a.second.second.first
      (Seq.pair a.second.first a.second.second.second.second))
  exact d.intro.proof

private def anyEmpty := Tree.generalize 8 (Tree.generalize 4 emptyUnique)

private def sameIndex : Rule (conj (vacuous 139) scan) (oneAt 136) := by
  let H := conj (vacuous 139) scan
  have h : Seq [H] H := Seq.top
  have c := (Seq.mp.liftTree lastValue).mp h.second.second
  have d : Seq [H] (oneAt 136) := by
    apply Seq.obtainEx h.second.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [atZero,ex 162 atZero,H]
    have a : Seq Γ atZero := Seq.top
    have t : Seq Γ (imp (vacuous 161) (imp (vacuous 139) (eq 161 139))) :=
      ((Seq.mp.liftTree anyEmpty).inst 161 (by decide)).inst 139 (by decide)
    have e := (t.mp a.first).mp h.first.weak.weak
    have v : Seq Γ (read (B.ArithGraph.entry (160 : Fin 163) 139 162)) :=
      eqMove e a.second.first (by decide)
    have k : Seq [H] (imp (value 162) (eq 162 136)) := c.inst 162 (by decide)
    have z := k.weak.weak.mp (Alpha.convert v (by decide))
    exact eqMove z a.second.second (by decide)
  exact d.intro.proof

def powerZero : Rule (conj (vacuous 139) power) (oneAt 136) := by
  let H := conj (vacuous 139) power
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (oneAt 136) := by
    apply Seq.obtainEx ((Seq.mp.liftTree extract).mp h.second) _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree sameIndex).mp (Seq.pair h.first.weak Seq.top)
  exact d.intro.proof

private def belowOne : Rule (conj (vacuous 2) (oneAt 136)) (mem 2 136) := by
  let H := conj (vacuous 2) (oneAt 136)
  have h : Seq [H] H := Seq.top
  have n : Seq [H] (neg (all 0 (imp (vacuous 0) (neg (succAt 0 136))))) := h.second
  have d : Seq [H] (mem 2 136) := by
    apply Seq.raa _ n.weak
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.deny _ Seq.top.weak.weak
    let Γ := [succAt 0 136,vacuous 0,neg (mem 2 136),H]
    have a : Seq Γ (succAt 0 136) := Seq.top
    have v : Seq Γ (iff (mem 0 136) (imp (neg (mem 0 0)) (eq 0 0))) := a.inst 0 (by decide)
    have r := v.second.mp (Seq.intro (Seq.ax (.refl 0)))
    have e : Seq Γ (imp (vacuous 0) (imp (vacuous 2) (eq 0 2))) :=
      ((Seq.mp.liftTree anyEmpty).inst 0 (by decide)).inst 2 (by decide)
    exact eqMove ((e.mp Seq.top.weak).mp h.first.weak.weak.weak) r rfl
  exact d.intro.proof

private def succExists : Rule (nat 70) (ex 134 (succAt 70 134)) := by
  have h : Seq [nat 70] (nat 70) := Seq.top
  have a : Seq [nat 70] (inductiveAtZero.change 0 70) := Alpha.convert h (by decide)
  have t : Seq [nat 70] (imp (inductiveAtZero.change 0 70) (ex 5 (succAt 70 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 70 (by decide)
  have v : Seq [nat 70] (ex 134 (succAt 70 134)) := Alpha.convert (t.mp a) (by decide)
  exact v.intro.proof

private def incoming := conj (nat 70) (conj powLaw (conj (succAt 70 134) (vacuous 139)))

private def naturalArgs : Rule incoming (conj (nat 134) (nat 139)) := by
  have h : Seq [incoming] incoming := Seq.top
  have t : Seq [incoming] (imp (inductiveAtZero.change 0 70)
      (all 5 (imp (succAt 70 5) (inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 70 (by decide)
  have a : Seq [incoming] (inductiveAtZero.change 0 70) := Alpha.convert h.first (by decide)
  have s : Seq [incoming] (imp (succAt 70 134) (inductiveAtZero.change 0 134)) :=
    (t.mp a).inst 134 (by decide)
  have b : Seq [incoming] (imp (vacuous 139) (inductiveAtZero.change 0 139)) :=
    (Seq.mp.liftTree Induction.natBase).inst 139 (by decide)
  have u : Seq [incoming] (nat 134) := Alpha.convert (s.mp h.second.second.first) (by decide)
  have v : Seq [incoming] (nat 139) := Alpha.convert (b.mp h.second.second.second) (by decide)
  exact (Seq.pair u v).intro.proof

private def result := conj (nat 142)
  (conj (read (B.ArithGraph.exponentiation (134 : Fin 160) 139 142))
    (all 143 (imp (read (B.ArithGraph.exponentiation (134 : Fin 160) 139 143)) (eq 142 143))))

private def hasPower : Rule incoming (ex 136 power) := by
  have h : Seq [incoming] incoming := Seq.top
  have p : Seq [incoming] (imp (conj (nat 134) (nat 139)) (ex 142 result)) :=
    Inst.atPair h.second.first 134 139 (by decide) (by decide) (by decide) (by decide +kernel)
  have e := p.mp ((Seq.mp.liftTree naturalArgs).mp h)
  have d : Seq [incoming] (ex 136 power) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have t : Seq [result,incoming] result := Seq.top
    apply Seq.deny t.second.first.weak
    have n : Seq [all 136 (neg power),result,incoming] (all 136 (neg power)) := Seq.top
    exact Inst.atName n 142 (by decide) (by decide +kernel)
  exact d.intro.proof

private def chosen := conj (vacuous 4) (conj incoming (conj power (vacuous 2)))

private def within : Rule chosen (sizedAt 4) := by
  have h : Seq [chosen] chosen := Seq.top
  have a := h.second.first.second.second
  have b := h.second.second
  have valueOne := (Seq.mp.liftTree powerZero).mp (Seq.pair a.second b.first)
  have m := (Seq.mp.liftTree belowOne).mp (Seq.pair b.second valueOne)
  have e : Seq [chosen] (imp (vacuous 139) (imp (vacuous 4) (eq 139 4))) :=
    ((Seq.mp.liftTree anyEmpty).inst 139 (by decide)).spec
  have p : Seq [chosen] (imp (vacuous 2) (inductiveAtZero.change 0 2)) :=
    (Seq.mp.liftTree Induction.natBase).inst 2 (by decide)
  have cap := Seq.pair ((e.mp a.second).mp h.first) (Seq.pair a.first (Seq.pair b.first m))
  exact (Seq.pair (p.mp b.second)
    (Seq.witness 134 (Seq.witness 139 (Seq.witness 136 cap)))).intro.proof

private def supply : Rule (conj (nat 70) powLaw) startCode := by
  let H := conj (nat 70) powLaw
  have h : Seq [vacuous 4,H] H := Seq.top.weak
  have v : Seq [vacuous 4,H] (vacuous 4) := Seq.top
  have i : Seq [] (ex 139 (vacuous 139)) := Alpha.convert (Seq.ax .empty) (by decide)
  have j : Seq [] (ex 2 (vacuous 2)) := Alpha.convert (Seq.ax .empty) (by decide)
  have d : Seq [vacuous 4,H] (ex 2 (sizedAt 4)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree succExists).mp h.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree i.proof) _ (fresh (by decide)) (by decide)
    let Γ := [vacuous 139,succAt 70 134,vacuous 4,H]
    have t : Seq Γ incoming := Seq.pair h.first.weak.weak
      (Seq.pair h.second.weak.weak (Seq.pair Seq.top.weak Seq.top))
    apply Seq.obtainEx ((Seq.mp.liftTree hasPower).mp t) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree j.proof) _ (fresh (by decide)) (by decide)
    have u : Seq (vacuous 2::power::Γ) chosen := Seq.pair v.weak.weak.weak.weak
      (Seq.pair t.weak.weak (Seq.pair Seq.top.weak Seq.top))
    exact Seq.witness 2 ((Seq.mp.liftTree within).mp u)
  exact (Seq.gen 4 d.intro (fresh (by decide))).intro.proof

def derive : Rule arithmetic startCode := by
  have h : Seq [arithmetic] arithmetic := Seq.top
  have n : Seq [arithmetic] (nat 70) := h.first.first.first.first.first.second.first.first
  exact ((Seq.mp.liftTree supply).mp (Seq.pair n h.second.second.second)).intro.proof

#print axioms powerZero
#print axioms derive

end LTF.UD1.StartCode
