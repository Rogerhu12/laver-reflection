import LTF.UD1.IterInitial

/-! The extended path satisfies the recurrence at *every* old index.
At the last index the new value is identified by functionality of the
extended fiber. Before it, both cells come from the old graph. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Iteration
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open LTF.U1.Arithmetic (le addLaw mulLaw powLaw laws)

def ready (k : Kind) := conj pre (conj (record k 130 4 139)
  (conj (N 4) (advance k 139 142)))

private def retain (k : Kind) : Rule (ready k) (start k 160) := by
  have d : Seq [ready k] (ready k) := Seq.top
  have u : Seq [ready k] (imp (cell 130 110 111) (cell 160 110 111)) :=
    (d.first.first.second.first.inst 110 (by decide)).inst 111 (by decide)
  have m : Seq [ready k] (start k 160) := by
    apply Seq.obtainEx d.second.first.second.second.first _
      (fresh (by cases k <;> decide)) (by cases k <;> decide)
    apply Seq.obtainEx Seq.top _ (fresh (by cases k <;> decide)) (by cases k <;> decide)
    let p := conj (vacuous 110) (conj (cell 130 110 111) (initial k 111))
    have h : Seq [p,ex 111 p,ready k] p := Seq.top
    exact Seq.witness 110 (Seq.witness 111 (Seq.pair h.first
      (Seq.pair (u.weak.weak.mp h.second.first) h.second.second)))
  exact m.intro.proof

private def args := conj (succAt 110 111) (conj (cell 160 110 114) (cell 160 111 115))

private def belongs : Rule (N 4) (imp (mem 110 4) (imp (succAt 110 111) (le 111 4))) := by
  have j : Seq [N 4] (imp (N 4) (Readout.OrbitCover.interval 4)) :=
    (Seq.mp.liftTree Readout.OrbitCover.bounds).inst 4 (by decide)
  exact (((j.mp Seq.top).second.inst 110 (by decide)).inst 111 (by decide)).intro.proof

private def retrieve : Rule pre
    (imp (le 111 4) (imp (cell 160 111 115) (cell 130 111 115))) := by
  have p : Seq [pre] before := (Seq.mp.liftTree earlier).mp Seq.top
  have x : Seq [pre] (imp (le 110 4) (imp (cell 160 110 115) (cell 130 110 115))) :=
    p.spec.inst 115 (by decide)
  have y : Seq [pre] (imp (le 111 4) (imp (cell 160 111 115) (cell 130 111 115))) :=
    (Seq.gen 110 x (fresh (by decide))).inst 111 (by decide)
  exact y.intro.proof

private def interior (k : Kind) :
    Rule (ready k) (imp args (imp (mem 110 4) (advance k 114 115))) := by
  let Γ := [mem 110 4,args,ready k]
  have h : Seq Γ (ready k) := Seq.top.weak.weak
  have a : Seq Γ args := Seq.top.weak
  have i : Seq Γ (le 110 4) := Seq.intro (Seq.boom Seq.top.weak Seq.top)
  have j := (((Seq.mp.liftTree belongs).mp h.second.second.first).mp
    (Seq.top : Seq Γ (mem 110 4))).mp a.first
  have p := (Seq.mp.liftTree earlier).mp h.first
  have r : Seq Γ (imp (le 110 4) (imp (cell 160 110 114) (cell 130 110 114))) :=
    p.spec.inst 114 (by decide)
  have s := (Seq.mp.liftTree retrieve).mp h.first
  have t := h.second.first.second.second.second.first
  have w := ((t.spec.mp (Seq.top : Seq Γ (mem 110 4))).spec.mp a.first)
  exact ((w.spec.mp ((r.mp i).mp a.second.first)).spec.mp
    ((s.mp j).mp a.second.second)).intro.intro.intro.proof

private def endIndex : Rule (succAt 4 5) (imp (succAt 110 111)
    (imp (eq 110 4) (eq 111 5))) := by
  let Γ := [eq 110 4,succAt 110 111,succAt 4 5]
  have e : Seq Γ (eq 110 4) := Seq.top
  have t : Seq Γ (succAt 4 111) := eqMove e Seq.top.weak (by decide)
  have w : Seq Γ (imp (succAt 4 111) (imp (succAt 4 5) (eq 111 5))) :=
    ((Seq.mp.liftTree successors).spec.inst 111 (by decide)).spec
  exact ((w.mp t).mp Seq.top.weak.weak).intro.intro.intro.proof

private def identify : Rule pre (imp (cell 130 4 139) (imp args
    (imp (eq 110 4) (conj (eq 139 114) (eq 142 115))))) := by
  let Γ := [eq 110 4,args,cell 130 4 139,pre]
  have e : Seq Γ (eq 110 4) := Seq.top
  have a : Seq Γ args := Seq.top.weak
  have h : Seq Γ pre := Seq.top.weak.weak.weak
  have j := (((Seq.mp.liftTree endIndex).mp h.second.first).mp a.first).mp e
  have p : Seq Γ (cell 160 4 114) := eqMove e a.second.first (by decide)
  have q : Seq Γ (cell 160 5 115) := eqMove j a.second.second (by decide)
  have u : Seq Γ (imp (le 4 4) (imp (cell 160 4 114) (cell 130 4 114))) :=
    (((Seq.mp.liftTree earlier).mp h).inst 4 (by decide)).inst 114 (by decide)
  have b := (u.mp (Seq.intro (Seq.ax (.refl 4)))).mp p
  have m : Seq Γ (imp (cell 160 5 115) (eq 115 142)) :=
    ((Seq.mp.liftTree atEnd).mp h).second.inst 115 (by decide)
  have v := Tree.generalize 128 (Tree.generalize 127
    (Tree.generalize 143 (Tree.generalize 113 agree)))
  have z : Seq Γ (imp (single 130 4) (imp (le 4 4)
      (imp (cell 130 4 114) (imp (cell 130 4 139) (eq 139 114))))) :=
    ((((Seq.mp.liftTree v).inst 130 (by decide)).inst 4 (by decide)).inst 114
      (by decide)).inst 139 (by decide)
  have g := (((z.mp h.second.second.first.second).mp (Seq.intro (Seq.ax (.refl 4)))).mp b).mp
    (Seq.top.weak.weak : Seq Γ (cell 130 4 139))
  have s : Seq Γ (imp (eq 115 142) (eq 142 115)) :=
    ((Seq.mp.liftTree reverseEq).inst 115 (by decide)).inst 142 (by decide)
  exact (Seq.pair g (s.mp (m.mp q))).intro.intro.intro.intro.proof

private def boundary (k : Kind) :
    Rule (ready k) (imp args (imp (eq 110 4) (advance k 114 115))) := by
  let Γ := [eq 110 4,args,ready k]
  have h : Seq Γ (ready k) := Seq.top.weak.weak
  have p := ((Seq.mp.liftTree identify).mp h.first).mp h.second.first.second.second.second.second
  have e : Seq Γ (conj (eq 139 114) (eq 142 115)) := (p.mp Seq.top.weak).mp Seq.top
  have q : Seq Γ (advance k 114 142) := by
    have v := eqMove e.first h.second.second.second (by cases k <;> decide)
    cases k <;> exact v
  have w := eqMove e.second q (by cases k <;> decide)
  have s : Seq Γ (advance k 114 115) := by cases k <;> exact w
  exact s.intro.intro.intro.proof

def carry (k : Kind) : Rule (ready k) (path k 160 5) := by
  let Γ := [cell 160 111 115,cell 160 110 114,succAt 110 111,mem 110 5,ready k]
  have h : Seq Γ (ready k) := Seq.top.weak.weak.weak.weak
  have z : Seq Γ args := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have t : Seq Γ (iff (mem 110 5) (le 110 4)) := h.first.second.first.inst 110 (by decide)
  have i := ((Seq.mp.liftTree (interior k)).mp h).mp z
  have b := ((Seq.mp.liftTree (boundary k)).mp h).mp z
  have r : Seq Γ (advance k 114 115) :=
    splitOr (t.first.mp Seq.top.weak.weak.weak) (i.weak.mp Seq.top) (b.weak.mp Seq.top)
  have a := Seq.gen 115 r.intro (fresh (by cases k <;> decide))
  have c := Seq.gen 114 a.intro (fresh (by cases k <;> decide))
  have d := Seq.gen 111 c.intro (fresh (by cases k <;> decide))
  exact (Seq.gen 110 d.intro (fresh (by cases k <;> decide))).intro.proof

def continueRecord (k : Kind) : Rule (ready k) (record k 160 5 142) := by
  have h : Seq [ready k] (ready k) := Seq.top
  have u := (Seq.mp.liftTree extensionValid).mp h.first
  have s := (Seq.mp.liftTree (retain k)).mp h
  have t := (Seq.mp.liftTree (carry k)).mp h
  exact (Seq.pair u.first (Seq.pair u.second (Seq.pair s (Seq.pair t h.first.first.first)))).intro.proof

#print axioms continueRecord
end LTF.UD1.Iteration
