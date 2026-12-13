/- Adapted for the G14 column construction from LTF/UG3/Four.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.C.MemberTest
import LTF.U1.Rules

/-! Four indices and their length, obtained by four applications of
the successor clause of Infinity. All the inequalities follow from
the membership chain and Foundation. -/
namespace LTF.UG2.Column.Four
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def distinct := conj (neg (eq 20 21)) (conj (neg (eq 20 23)) (conj (neg (eq 20 24))
  (conj (neg (eq 21 23)) (conj (neg (eq 21 24)) (neg (eq 23 24))))))
def axes := conj (mem 20 6) (conj (mem 21 6) (conj (mem 23 6) (conj (mem 24 6) distinct)))

private def natural (i : Nat) := Statement.inductiveAtZero.change 0 i
private def nextInfo (x y : Nat) := conj (mem x y)
  (conj (all 33 (imp (mem 33 x) (mem 33 y))) (imp (natural x) (natural y)))

private def step : Tree (all 31 (all 32 (imp (succAt 31 32) (nextInfo 31 32)))) := by
  let Γ := [succAt 31 32]
  have s : Seq Γ (succAt 31 32) := Seq.top
  have m : Seq Γ (iff (mem 31 32) (imp (neg (mem 31 31)) (eq 31 31))) :=
    s.inst 31 (by decide)
  have a := m.second.mp (Seq.intro (Seq.ax (.refl 31)))
  have q : Seq Γ (iff (mem 33 32) (imp (neg (mem 33 31)) (eq 33 31))) :=
    s.inst 33 (by decide)
  have b : Seq Γ (all 33 (imp (mem 33 31) (mem 33 32))) :=
    Seq.gen 33 (Seq.intro (q.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))))
      (fresh (by decide))
  have r : Seq Γ (imp (natural 31) (all 5 (imp (succAt 31 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 31 (by decide)
  have p : Seq (natural 31::Γ) (imp (succAt 31 32) (natural 32)) :=
    (r.weak.mp Seq.top).inst 32 (by decide)
  have w := Seq.pair a (Seq.pair b (p.mp s.weak).intro)
  exact .generalize 31 (.generalize 32 w.intro.proof)

private def apart : Tree (all 31 (all 32 (imp (mem 31 32) (neg (eq 31 32))))) := by
  let Γ := [eq 31 32,mem 31 32]
  have e : Seq Γ (eq 31 32) := Seq.top
  have m : Seq Γ (mem 31 32) := Seq.top.weak
  have q : Seq Γ (neg (mem 32 32)) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst 32 (by decide)
  have a : Seq Γ (mem 32 32) := eqMove e m rfl
  exact .generalize 31 (.generalize 32 (Seq.deny a q).intro.proof)

private def start (x : Nat) := conj (vacuous x) (mem x 26)
private def follow (x y : Nat) := conj (succAt x y) (mem y 26)
private def inductiveSet := conj (ex 20 (start 20)) (all 4 (imp (mem 4 26) (ex 5 (follow 4 5))))
private def ctx := [follow 24 6,follow 23 24,follow 21 23,follow 20 21,start 20,inductiveSet]

private def collect : Seq ctx (conj (natural 6) axes) := by
  have z : Seq ctx (start 20) := Seq.top.weak.weak.weak.weak
  have a : Seq ctx (nextInfo 20 21) :=
    (((Seq.mp.liftTree step).inst 20 (by decide)).inst 21 (by decide)).mp
      (Seq.top (p := follow 20 21)).weak.weak.weak.first
  have b : Seq ctx (nextInfo 21 23) :=
    (((Seq.mp.liftTree step).inst 21 (by decide)).inst 23 (by decide)).mp
      (Seq.top (p := follow 21 23)).weak.weak.first
  have c : Seq ctx (nextInfo 23 24) :=
    (((Seq.mp.liftTree step).inst 23 (by decide)).inst 24 (by decide)).mp
      (Seq.top (p := follow 23 24)).weak.first
  have d : Seq ctx (nextInfo 24 6) :=
    (((Seq.mp.liftTree step).inst 24 (by decide)).inst 6 (by decide)).mp
      (Seq.top (p := follow 24 6)).first
  have f : Seq ctx (imp (vacuous 20) (natural 20)) :=
    (Seq.mp.liftTree Induction.natBase).inst 20 (by decide)
  have n := d.second.second.mp (c.second.second.mp (b.second.second.mp
    (a.second.second.mp (f.mp z.first))))
  have m20_23 : Seq ctx (mem 20 23) := (b.second.first.inst 20 (by decide)).mp a.first
  have m20_24 : Seq ctx (mem 20 24) := (c.second.first.inst 20 (by decide)).mp m20_23
  have m21_24 : Seq ctx (mem 21 24) := (c.second.first.inst 21 (by decide)).mp b.first
  have m20_6 : Seq ctx (mem 20 6) := (d.second.first.inst 20 (by decide)).mp m20_24
  have m21_6 : Seq ctx (mem 21 6) := (d.second.first.inst 21 (by decide)).mp m21_24
  have m23_6 : Seq ctx (mem 23 6) := (d.second.first.inst 23 (by decide)).mp c.first
  have n20_21 : Seq ctx (neg (eq 20 21)) :=
    (((Seq.mp.liftTree apart).inst 20 (by decide)).inst 21 (by decide)).mp a.first
  have n20_23 : Seq ctx (neg (eq 20 23)) :=
    (((Seq.mp.liftTree apart).inst 20 (by decide)).inst 23 (by decide)).mp m20_23
  have n20_24 : Seq ctx (neg (eq 20 24)) :=
    (((Seq.mp.liftTree apart).inst 20 (by decide)).inst 24 (by decide)).mp m20_24
  have n21_23 : Seq ctx (neg (eq 21 23)) :=
    (((Seq.mp.liftTree apart).inst 21 (by decide)).inst 23 (by decide)).mp b.first
  have n21_24 : Seq ctx (neg (eq 21 24)) :=
    (((Seq.mp.liftTree apart).inst 21 (by decide)).inst 24 (by decide)).mp m21_24
  have n23_24 : Seq ctx (neg (eq 23 24)) :=
    (((Seq.mp.liftTree apart).inst 23 (by decide)).inst 24 (by decide)).mp c.first
  have ns : Seq ctx distinct := Seq.pair n20_21 (Seq.pair n20_23 (Seq.pair n20_24
    (Seq.pair n21_23 (Seq.pair n21_24 n23_24))))
  exact Seq.pair n (Seq.pair m20_6 (Seq.pair m21_6 (Seq.pair m23_6 (Seq.pair d.first ns))))

private def result := ex 20 (ex 21 (ex 23 (ex 24 (ex 6 (conj (natural 6) axes)))))

private def witnesses : Seq [inductiveSet] result := by
  have h : Seq [inductiveSet] inductiveSet := Seq.top
  apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
  have v20 : Seq [inductiveSet] (imp (mem 20 26) (ex 5 (follow 20 5))) :=
    h.second.inst 20 (by decide)
  have w20 : Seq [inductiveSet] (imp (mem 20 26) (ex 21 (follow 20 21))) :=
    Alpha.convert v20 (by decide)
  apply Seq.obtainEx (w20.weak.mp (Seq.top (p := start 20)).second) _
    (fresh (by decide)) (by decide)
  have v21 : Seq [inductiveSet] (imp (mem 21 26) (ex 5 (follow 21 5))) :=
    h.second.inst 21 (by decide)
  have w21 : Seq [inductiveSet] (imp (mem 21 26) (ex 23 (follow 21 23))) :=
    Alpha.convert v21 (by decide)
  apply Seq.obtainEx (w21.weak.weak.mp (Seq.top (p := follow 20 21)).second) _
    (fresh (by decide)) (by decide)
  have v23 : Seq [inductiveSet] (imp (mem 23 26) (ex 5 (follow 23 5))) :=
    h.second.inst 23 (by decide)
  have w23 : Seq [inductiveSet] (imp (mem 23 26) (ex 24 (follow 23 24))) :=
    Alpha.convert v23 (by decide)
  apply Seq.obtainEx (w23.weak.weak.weak.mp (Seq.top (p := follow 21 23)).second) _
    (fresh (by decide)) (by decide)
  have v24 : Seq [inductiveSet] (imp (mem 24 26) (ex 5 (follow 24 5))) :=
    h.second.inst 24 (by decide)
  have w24 : Seq [inductiveSet] (imp (mem 24 26) (ex 6 (follow 24 6))) :=
    Alpha.convert v24 (by decide)
  apply Seq.obtainEx (w24.weak.weak.weak.weak.mp (Seq.top (p := follow 23 24)).second) _
    (fresh (by decide)) (by decide)
  exact Seq.witness 20 (Seq.witness 21 (Seq.witness 23 (Seq.witness 24 (Seq.witness 6 collect))))

def construct : Tree (ex 20 (ex 21 (ex 23 (ex 24 (ex 6
    (conj (Statement.inductiveAtZero.change 0 6) axes)))))) := by
  have h : Seq [] (ex 26 inductiveSet) := Alpha.convert (Seq.ax .infinity) (by decide)
  exact (Seq.obtainEx h witnesses (fresh (by decide)) (by decide)).proof

end LTF.UG2.Column.Four
