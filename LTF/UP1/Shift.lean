import LTF.UP1.Double
import LTF.UP1.ZeroLeft

/-! Move one successor from the length of an addition graph to its
initial value. Read the result from the very same last cell. -/
namespace LTF.UP1.Shift
open LTF LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural state)
open EntryCanon (query)
open LTF.UP1.Add (iteration)
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def larger := state (eq 121 162) (succAt 163 164) 60 123 124
private def input := conj (natural 121) (conj (natural 123) (conj (succAt 121 122) larger))
private def point (i b : Nat) := conj (natural b)
  (conj (le 121 b) (all 91 (imp (succAt b 91) (iteration 122 i 91))))
private def test (i : Nat) := imp (le i 123) (all 90 (imp (query 60 i 90) (point i 90)))

private def entry0 := conj (vacuous 161) (conj (query 60 161 162) (eq 121 162))
private def start := ex 161 (ex 162 entry0)
private def startAt : Rule (conj start (vacuous 4)) (query 60 4 121) := by
  let p := conj start (vacuous 4)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (query 60 4 121) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [entry0,ex 162 entry0,p]
    have v : Seq Γ entry0 := Seq.top
    have k : Seq Γ (imp (vacuous 161) (imp (vacuous 4) (eq 161 4))) :=
      (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 161 (by decide)
    have e := (k.mp v.first).mp h.second.weak.weak
    have a : Seq Γ (query 60 4 162) := eqMove e v.second.first (by decide)
    exact eqMove (reverse v.second.second) a (by decide)
  exact d.intro.proof

private def slot := conj (query 60 4 40) (Append.single 60 4 40)
private def baseCtx := [query 60 4 90,le 4 123,vacuous 4,input]

private def baseValue : Seq baseCtx (eq 121 90) := by
  have h : Seq baseCtx input := Seq.top.weak.weak.weak
  have w := h.second.second.second
  have a : Seq baseCtx (imp (le 4 123) (ex 40 slot)) := w.first.second.inst 4 (by decide)
  have t := (Seq.mp.liftTree startAt).mp (Seq.pair w.second.first
    (Seq.top.weak.weak : Seq baseCtx (vacuous 4)))
  apply Seq.obtainEx (a.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
  let Γ := slot::baseCtx
  have s : Seq Γ slot := Seq.top
  have u : Seq Γ (imp (query 60 4 121) (eq 121 40)) := s.second.inst 121 (by decide)
  have v : Seq Γ (imp (query 60 4 90) (eq 90 40)) := s.second.inst 90 (by decide)
  exact eqMove (reverse (v.mp Seq.top.weak)) (u.mp t.weak) (by decide)

private def base : Rule input (Induction.base (test 0)) := by
  have h : Seq baseCtx input := Seq.top.weak.weak.weak
  have n : Seq baseCtx (natural 90) := by
    have a := eqMove baseValue h.first (by decide)
    exact a
  have v : Seq baseCtx (all 91 (imp (succAt 90 91) (iteration 122 4 91))) := by
    apply Seq.gen 91 _ (fresh (by decide))
    apply Seq.intro
    let Γ := succAt 90 91::baseCtx
    have s : Seq Γ (succAt 121 91) :=
      eqMove (reverse baseValue).weak (Seq.top : Seq Γ (succAt 90 91)) (by decide)
    have k : Seq Γ (imp (succAt 121 91) (natural 91)) :=
      (((Seq.mp.liftTree Induction.natStep).inst 121 (by decide)).mp h.first.weak).inst 91 (by decide)
    have u : Seq Γ (imp (succAt 121 122) (imp (succAt 121 91) (eq 122 91))) :=
      (((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique)))).inst
        121 (by decide)).inst 122 (by decide)).inst 91 (by decide)
    have a : Seq Γ (imp (conj (vacuous 4) (conj (natural 91) (eq 122 91)))
        (iteration 122 4 91)) :=
      ((Seq.mp.liftTree (Tree.generalize 152 (Tree.generalize 180 Add.initial))).inst 122
        (by decide)).inst 91 (by decide)
    have e := (u.mp h.second.second.first.weak).mp s
    exact a.mp (Seq.pair Seq.top.weak.weak.weak (Seq.pair (k.mp s) e))
  have p : Seq baseCtx (point 4 90) := Seq.pair n (Seq.pair baseValue.weak.intro v)
  have d : Seq [input] (Induction.base (test 0)) := by
    change Seq [input] (all 4 (imp (vacuous 4) (test 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 90 p.intro (fresh (by decide))
  exact d.intro.proof

private def transition := conj (natural 4) (conj (succAt 4 5)
  (conj (point 4 40) (succAt 40 90)))
private def moved := conj (iteration 122 4 90) (mem 121 90)

private def move : Rule transition moved := by
  have h : Seq [transition] transition := Seq.top
  have s := h.second.second.second
  have w : Seq [transition] (iff (mem 121 90) (le 121 40)) := s.inst 121 (by decide)
  have u : Seq [transition] (imp (succAt 40 90) (iteration 122 4 90)) :=
    h.second.second.first.second.second.inst 90 (by decide)
  exact (Seq.pair (u.mp s) (w.second.mp h.second.second.first.second.first)).intro.proof

private def runStep : Rule transition (point 5 90) := by
  have h : Seq [transition] transition := Seq.top
  have m := (Seq.mp.liftTree move).mp h
  have k : Seq [transition] (imp (succAt 40 90) (natural 90)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 40 (by decide)).mp
      h.second.second.first.first).inst 90 (by decide)
  have n := k.mp h.second.second.second
  have l : Seq [transition] (le 121 90) := Seq.intro (Seq.boom m.second.weak Seq.top)
  have b : Seq [transition] (all 91 (imp (succAt 90 91) (iteration 122 5 91))) := by
    have q : Seq [transition] (imp (succAt 90 91) (natural 91)) :=
      (((Seq.mp.liftTree Induction.natStep).inst 90 (by decide)).mp n).inst 91 (by decide)
    have a : Seq [transition] (imp (conj (natural 4) (conj (succAt 4 5)
        (conj (natural 91) (conj (succAt 90 91) (iteration 122 4 90))))) (iteration 122 5 91)) :=
      (((Seq.mp.liftTree (Tree.generalize 152 (Tree.generalize 180
        (Tree.generalize 181 Add.advance)))).inst 122 (by decide)).inst 90 (by decide)).inst 91 (by decide)
    apply Seq.gen 91 _ (fresh (by decide))
    apply Seq.intro
    exact a.weak.mp (Seq.pair h.first.weak (Seq.pair h.second.first.weak
      (Seq.pair (q.weak.mp Seq.top) (Seq.pair Seq.top m.first.weak))))
  exact (Seq.pair n (Seq.pair l b)).intro.proof

private def ctx := [query 60 5 90,le 5 123,succAt 4 5,test 4,natural 4,input]
private def earlier : Seq ctx (mem 4 123) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have m : Seq ctx (imp (conj (natural 123) (conj (succAt 4 5) (le 5 123))) (mem 4 123)) :=
    (Seq.mp.liftTree (Tree.generalize 113 Double.prior)).inst 123 (by decide)
  exact m.mp (Seq.pair h.second.first (Seq.pair Seq.top.weak.weak Seq.top.weak))

private def advanced : Seq (slot::ctx) transition := by
  let Γ := slot::ctx
  have h : Seq Γ input := Seq.top.weak.weak.weak.weak.weak.weak
  have y : Seq Γ (query 60 5 90) := Seq.top.weak
  have a : Seq Γ slot := Seq.top
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have i : Seq Γ (test 4) := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (natural 4) := Seq.top.weak.weak.weak.weak.weak
  have e : Seq Γ (imp (query 60 4 40) (point 4 40)) :=
    (i.mp (Seq.intro (Seq.boom earlier.weak.weak Seq.top))).inst 40 (by decide)
  have w := h.second.second.second.second.second.first
  have t : Seq Γ (imp (succAt 4 5) (all 163 (imp (query 60 4 163)
      (all 164 (imp (query 60 5 164) (succAt 163 164)))))) :=
    ((w.inst 4 (by decide)).mp earlier.weak).inst 5 (by decide)
  have u : Seq Γ (imp (query 60 5 90) (succAt 40 90)) :=
    (((t.mp s).inst 40 (by decide)).mp a.first).inst 90 (by decide)
  exact Seq.pair n (Seq.pair s (Seq.pair (e.mp a.first) (u.mp y)))

private def prepared : Seq ctx (conj (point 5 90) moved) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak.weak
  have a : Seq ctx (imp (le 4 123) (ex 40 slot)) :=
    h.second.second.second.first.second.inst 4 (by decide)
  have x := a.mp (Seq.intro (Seq.boom earlier.weak Seq.top))
  have u := (Seq.mp.liftTree runStep).mp advanced
  have v := (Seq.mp.liftTree move).mp advanced
  exact Seq.obtainEx x (Seq.pair u v) (fresh (by decide)) (by decide)

private def step : Rule input (Induction.onNaturals (test 0)) := by
  have r := prepared.first
  have d : Seq [input] (Induction.onNaturals (test 0)) := by
    change Seq [input] (all 4 (imp (natural 4) (imp (test 4)
      (all 5 (imp (succAt 4 5) (test 5))))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 90 r.intro (fresh (by decide))
  exact d.intro.proof


private def finish : Rule input (imp (natural 125) (imp (succAt 125 123)
    (conj (iteration 122 125 124) (mem 121 124)))) := by
  let Γ := [succAt 125 123,natural 125,input]
  have h : Seq Γ input := Seq.top.weak.weak
  have b := (Seq.mp.liftTree base).mp h
  have k := (Seq.mp.liftTree step).mp h
  have i := Induction.guardedProof (test 0) ⟨by decide,by decide,by decide,by decide⟩
  have v : Seq Γ (imp (natural 125) (test 125)) :=
    (((Seq.mp.liftTree i).mp b).mp k).inst 125 (by decide)
  have j := Tree.generalize 4 (Tree.generalize 5 (Tree.generalize 90
    prepared.second.proof))
  have w : Seq Γ (imp input (imp (natural 125) (imp (test 125) (imp (succAt 125 123)
      (imp (le 123 123) (imp (query 60 123 124)
        (conj (iteration 122 125 124) (mem 121 124)))))))) :=
    (((Seq.mp.liftTree j).inst 125 (by decide)).inst 123 (by decide)).inst 124 (by decide)
  have t := (((w.mp h).mp Seq.top.weak).mp (v.mp Seq.top.weak)).mp Seq.top
  have r := (t.mp (Seq.intro (Seq.ax (.refl 123)))).mp h.second.second.second.second.second.second
  exact r.intro.intro.intro.proof

def derive : Rule (conj (natural 121) (conj (natural 123) (conj (succAt 121 122)
    (conj (natural 125) (conj (succAt 125 123) (iteration 121 123 124))))))
    (conj (iteration 122 125 124) (mem 121 124)) := by
  let t := conj (natural 121) (conj (natural 123) (conj (succAt 121 122)
    (conj (natural 125) (conj (succAt 125 123) (iteration 121 123 124)))))
  have h : Seq [t] t := Seq.top
  have x : Seq [t] (ex 60 larger) := by
    apply Seq.obtainEx h.second.second.second.second.second _ (fresh (by decide)) (by decide)
    let q := state (eq 121 162) (succAt 163 164) 65 123 124
    have a : Seq [q,t] q := Seq.top
    apply Seq.deny a.weak
    let y := all 60 (neg larger)
    exact (Seq.top : Seq [y,q,t] y).inst 65 (by decide)
  have a : Seq [larger,t] input := Seq.pair h.first.weak (Seq.pair h.second.first.weak
    (Seq.pair h.second.second.first.weak Seq.top))
  have y := ((Seq.mp.liftTree finish).mp a).mp h.second.second.second.first.weak
  have b := y.mp h.second.second.second.second.first.weak
  exact (Seq.obtainEx x b (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1.Shift
