import LTF.UG3.Inductive

/-! The specific set of natural numbers suffices for the converse
    to guarded induction. Its witnesses are used within the same
    transitive set. -/
namespace LTF.UG3.Natural
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same)
open Inward (ambient space)
open Induction (natBase natStep)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs i) = true) : Fresh i Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def omega := all 0 (iff (mem 0 3) Statement.inductiveAtZero)
def includes (r : Nat) := ex 3 (conj (mem 3 r) omega)
def evidence := conj (mem 3 200) omega
def data := conj (ambient 200) evidence

private def initial : Rule data (rel 200 base) := by
  let Γ := [rel 200 zero,mem 4 200,data]
  have d : Seq Γ data := Seq.top.weak.weak
  have p := (((Seq.mp.liftTree empty).mp d.first).mp Seq.top.weak).second.mp Seq.top
  have a : Seq Γ (iff (mem 4 3) (natAt 4)) := d.second.second.inst 4 (by decide)
  have m := a.second.mp ((Seq.mp.liftTree natBase).spec.mp p)
  exact (Seq.gen 4 m.intro.intro (fresh (by decide))).intro.proof

private def advance : Rule data (rel 200 step) := by
  let Γ := [rel 200 (succAt 4 5),mem 5 200,mem 4 3,mem 4 200,data]
  have d : Seq Γ data := Seq.top.weak.weak.weak.weak
  have x : Seq Γ (iff (mem 4 3) (natAt 4)) := d.second.second.inst 4 (by decide)
  have y : Seq Γ (iff (mem 5 3) (natAt 5)) := d.second.second.inst 5 (by decide)
  have r := (((Seq.mp.liftTree successor).mp d.first).mp Seq.top.weak.weak.weak).mp Seq.top.weak
  have z := ((Seq.mp.liftTree natStep).spec.mp (x.first.mp Seq.top.weak.weak)).spec.mp
    (r.second.mp Seq.top)
  have u := Seq.gen 5 (y.second.mp z).intro.intro (fresh (by decide))
  exact (Seq.gen 4 u.intro.intro (fresh (by decide))).intro.proof

private def back : Rule data (imp (rel 200 (natAt 6)) (natAt 6)) := by
  let Γ := [rel 200 (natAt 6),data]
  have t : Seq Γ (rel 200 (natAt 6)) := Seq.top
  have d : Seq Γ data := Seq.top.weak
  have n : Seq Γ (iff (mem 6 3) (natAt 6)) := d.second.second.inst 6 (by decide)
  have a := (t.spec.mp d.second.first).mp ((Seq.mp.liftTree initial).mp d)
  exact (n.first.mp (a.mp ((Seq.mp.liftTree advance).mp d))).intro.intro.proof

private def bounded : Rule data (closed 200) := by
  let Γ := [Statement.inductiveAtZero,data]
  have h : Seq Γ data := Seq.top.weak
  have u := space h.first.first h.first.second (by decide) (by decide) (by decide) (by decide)
  have d := (u.down h.second.first).mp (h.second.second.spec.second.mp Seq.top)
  exact (Seq.gen 0 d.intro (fresh (by decide))).intro.proof

def tests (r : Nat) := conj (closed r)
  (all 6 (iff (natAt 6) (rel r (natAt 6))))

def derive : Rule (ambient 200) (imp (includes 200) (tests 200)) := by
  have h : Seq [evidence,ambient 200] data := Seq.pair Seq.top.weak Seq.top
  have d := (Seq.mp.liftTree bounded).mp h
  have u := (Seq.mp.liftTree restrict).mp (Seq.pair h.first d)
  have v := (Seq.mp.liftTree back).mp h
  have w := Seq.pair d (Seq.gen 6 (Seq.pair u v) (fresh (by decide)))
  exact (Height.unpack [3] w (by decide)).intro.intro.proof

end LTF.UG3.Natural
