import LTF.UP1.Row
import LTF.C.Alpha

/-! Doubling a positive natural strictly increases it. Read the additive
iteration directly in the graph with the recorded final cell. -/
namespace LTF.UP1.Add
open LTF LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def cell (i a : Fin 181) := read (B.ArithGraph.entry (160 : Fin 181) i a)
private def atStart (i a : Fin 163) := read (B.ArithGraph.entry (160 : Fin 163) i a)
private def atValue (i a : Fin 164) := read (B.ArithGraph.entry (160 : Fin 164) i a)
private def atStep (i a : Fin 165) := read (B.ArithGraph.entry (160 : Fin 165) i a)
private def total := read (B.ArithGraph.totalSingle (160 : Fin 161) 113)
private def entry0 := conj (vacuous 161) (conj (atStart 161 162) (eq 113 162))
private def start := ex 161 (ex 162 entry0)
private def steps := read (B.ArithGraph.steps (fun _ a b => B.ArithGraph.successor a b)
  (113 : Fin 161) 113 160)
private def lastCell := read (B.ArithGraph.entry (160 : Fin 161) 113 111)
private def laws := conj total (conj start (conj steps lastCell))
private def slot := conj (atStart 4 162) (all 163 (imp (atValue 4 163) (eq 163 162)))
private def lower (i : Fin 181) := imp (le i.val 113)
  (all 180 (imp (cell i 180) (conj (le 113 180) (imp (pos i.val) (mem 113 180)))))

private def initialCell : Rule (conj start (vacuous 4)) (cell 4 113) := by
  let p := conj start (vacuous 4)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (cell 4 113) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [entry0,ex 162 entry0,p]
    have v : Seq Γ entry0 := Seq.top
    have k : Seq Γ (imp (vacuous 161) (imp (vacuous 4) (eq 161 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 161 (by decide)
    have a : Seq Γ (atStart 4 162) :=
      eqMove ((k.mp v.first).mp h.second.weak.weak) v.second.first (by decide)
    have b : Seq Γ (cell 4 162) := Alpha.convert a (by decide)
    apply Seq.raa b.weak
    exact eqMove v.second.second.weak
      (Seq.top : Seq (neg (cell 4 113)::Γ) (neg (cell 4 113))) (by decide)
  exact d.intro.proof

private def entrance := conj (cell 4 113) (conj (cell 4 180) (conj total (le 4 113)))

private def functional : Rule entrance (eq 113 180) := by
  have h : Seq [entrance] entrance := Seq.top
  have a : Seq [entrance] (imp (le 4 113) (ex 162 slot)) :=
    h.second.second.first.inst 4 (by decide)
  have d : Seq [entrance] (eq 113 180) := by
    apply Seq.obtainEx (a.mp h.second.second.second) _ (fresh (by decide)) (by decide)
    let Γ := [slot,entrance]
    have t : Seq Γ slot := Seq.top
    have u : Seq Γ (imp (atValue 4 113) (eq 113 162)) := t.second.inst 113 (by decide)
    have v : Seq Γ (imp ((atValue 4 163).change 163 180) (eq 180 162)) :=
      t.second.inst 180 (by decide)
    have e := u.mp (Alpha.convert h.first.weak (by decide))
    have f := v.mp (Alpha.convert h.second.first.weak (by decide))
    apply Seq.raa e.weak
    exact eqMove f.weak (Seq.top : Seq (neg (eq 113 180)::Γ) (neg (eq 113 180))) (by decide)
  exact d.intro.proof

private def base : Rule laws (Induction.base (lower 0)) := by
  let Γ := [cell 4 180,le 4 113,vacuous 4,laws]
  have h : Seq Γ laws := Seq.top.weak.weak.weak
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have i := (Seq.mp.liftTree initialCell).mp (Seq.pair h.second.first z)
  have a : Seq Γ entrance := Seq.pair i (Seq.pair Seq.top (Seq.pair h.first Seq.top.weak))
  have b : Seq Γ (le 113 180) := ((Seq.mp.liftTree functional).mp a).weak.intro
  have n : Seq Γ (neg (pos 4)) := by
    apply Seq.deny _ Seq.top
    apply Seq.gen 157 _ (fresh (by decide))
    have k : Seq Γ (neg (mem 157 4)) := z.inst 157 (by decide)
    exact Seq.deny Seq.top.second k.weak.weak
  have c : Seq Γ (imp (pos 4) (mem 113 180)) := Seq.intro (Seq.boom Seq.top n.weak)
  have d : Seq [laws] (Induction.base (lower 0)) := by
    change Seq [laws] (all 4 (imp (vacuous 4) (lower 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 180 (Seq.pair b c).intro (fresh (by decide))
  exact d.intro.proof

private def boundary := conj (transitive 113) (conj (succAt 4 5) (le 5 113))

private def earlier : Rule boundary (mem 4 113) := by
  have h : Seq [boundary] boundary := Seq.top
  have w : Seq [boundary] (iff (mem 4 5) (le 4 4)) := h.second.first.inst 4 (by decide)
  have m := w.second.mp (Seq.ax (.refl 4)).weak.intro
  have tr : Seq [boundary] (imp (mem 5 113) (all 2 (imp (mem 2 5) (mem 2 113)))) :=
    h.first.inst 5 (by decide)
  have r : Seq [boundary] (mem 4 113) := by
    let Γ := [neg (mem 4 113),boundary]
    have n : Seq Γ (neg (mem 4 113)) := Seq.top
    have t : Seq (mem 5 113::Γ) (imp (mem 4 5) (mem 4 113)) :=
      (tr.weak.weak.mp Seq.top).inst 4 (by decide)
    have e := h.second.second.weak.mp (Seq.deny (t.mp m.weak.weak) n.weak)
    have y : Seq Γ (mem 4 113) := eqMove e m.weak (by decide)
    exact Seq.raa y n
  exact r.intro.proof

private def input := conj (transitive 113) laws
private def ctx := [cell 5 180,le 5 113,succAt 4 5,lower 4,input]
private def delta := slot::ctx

private def next : Seq delta (mem 113 180) := by
  have h : Seq delta input := Seq.top.weak.weak.weak.weak.weak
  have w : Seq delta slot := Seq.top
  have y : Seq delta (cell 5 180) := Seq.top.weak
  have b : Seq delta (le 5 113) := Seq.top.weak.weak
  have s : Seq delta (succAt 4 5) := Seq.top.weak.weak.weak
  have k : Seq delta (lower 4) := Seq.top.weak.weak.weak.weak
  have m := (Seq.mp.liftTree earlier).mp (Seq.pair h.first (Seq.pair s b))
  have r : Seq delta (le 4 113) := Seq.intro (Seq.boom m.weak Seq.top)
  have u : Seq delta (imp (cell 4 162) (conj (le 113 162) (imp (pos 4) (mem 113 162)))) :=
    (k.mp r).inst 162 (by decide)
  have l := (u.mp (Alpha.convert w.first (by decide))).first
  have t := h.second.second.second.first
  have a : Seq delta (imp (succAt 4 5) (all 163 (imp (atValue 4 163)
      (all 164 (imp (atStep 5 164) (succAt 163 164)))))) :=
    ((t.inst 4 (by decide)).mp m).inst 5 (by decide)
  have d : Seq delta (imp ((atStep 5 164).change 164 180) (succAt 162 180)) :=
    (((a.mp s).inst 162 (by decide)).mp (Alpha.convert w.first (by decide))).inst 180 (by decide)
  have inc := d.mp (Alpha.convert y (by decide))
  have c : Seq delta (iff (mem 113 180) (le 113 162)) := inc.inst 113 (by decide)
  exact c.second.mp l

private def step : Rule input (Induction.step (lower 0)) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have b : Seq ctx boundary := Seq.pair h.first (Seq.pair Seq.top.weak.weak Seq.top.weak)
  have m := (Seq.mp.liftTree earlier).mp b
  have a : Seq ctx (imp (le 4 113) (ex 162 slot)) :=
    h.second.first.inst 4 (by decide)
  have x := a.mp (Seq.intro (Seq.boom m.weak Seq.top))
  have v := Seq.obtainEx x next (fresh (by decide)) (by decide)
  have r : Seq ctx (le 113 180) := Seq.intro (Seq.boom v.weak Seq.top)
  have z : Seq ctx (imp (pos 5) (mem 113 180)) := v.weak.intro
  have d : Seq [input] (Induction.step (lower 0)) := by
    change Seq [input] (all 4 (imp (lower 4) (all 5 (imp (succAt 4 5) (lower 5)))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 180 (Seq.pair r z).intro (fresh (by decide))
  exact d.intro.proof

private def finish : Rule (conj (nat 113) (conj (pos 113) laws)) (mem 113 111) := by
  let p := conj (nat 113) (conj (pos 113) laws)
  have h : Seq [p] p := Seq.top
  have w := h.second.second
  have n : Seq [p] (Statement.inductiveAtZero.change 0 113) := Alpha.convert h.first (by decide)
  have t : Seq [p] (imp (Statement.inductiveAtZero.change 0 113) (transitive 113)) :=
    (Seq.mp.liftTree Row.ordinal).inst 113 (by decide)
  have b := (Seq.mp.liftTree base).mp w
  have k := (Seq.mp.liftTree step).mp (Seq.pair (t.mp n) w)
  have i := Induction.unrestricted (lower 0) ⟨by decide,by decide,by decide,by decide⟩
  have u : Seq [p] (imp (Statement.inductiveAtZero.change 0 113) (lower 113)) :=
    (((Seq.mp.liftTree i).mp b).mp k).inst 113 (by decide)
  have a : Seq [p] (imp (cell 113 111) (conj (le 113 111) (imp (pos 113) (mem 113 111)))) :=
    ((u.mp n).mp (Seq.ax (.refl 113)).weak.intro).inst 111 (by decide)
  exact ((a.mp (Alpha.convert w.second.second.second (by decide))).second.mp h.second.first).intro.proof

def strict : Rule (conj (pos 113) (twice 113 111)) (mem 113 111) := by
  let p := conj (pos 113) (twice 113 111)
  have h : Seq [p] p := Seq.top
  let body := conj (read (B.ArithGraph.pairsOnly (160 : Fin 161) 113)) laws
  have a : Seq [body,p] body := Seq.top
  have d := (Seq.mp.liftTree finish).mp
    (Seq.pair h.second.first.weak (Seq.pair h.first.weak a.second))
  exact (Seq.obtainEx h.second.second.second d (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1.Add
