import LTF.C.Readout.Interval

/-! Relate the universal multiplication test on [0,r] to the existential
test on [0,d). Both directions use the original representative graph Q. -/
namespace LTF.C.Hilbert.Readout.Cells
open Formula
open Descent (edge)
open Orbit (Q)
open Coordinates (label)
open Table (cell triple inRange)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def simple := ex 16 (conj (succAt 16 120) (edge Q 16 130))

def forgetGuard : Rule (label 120 130) (left 120 130) := by
  let Γ := [neg (Coordinates.atZero 120 130),label 120 130]
  have t : Seq Γ (label 120 130) := Seq.top.weak
  have v : Seq Γ simple := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 16 Seq.top.second
  have d : Seq Γ (ex 150 (conj (succAt 150 120) (edge Q 150 130))) :=
    Alpha.convert v (by decide)
  exact d.intro.intro.proof

private def premise := conj Coordinates.total (cell 120 121 122)
private def ctx := [label 122 132,label 121 131,label 120 130,premise]

private def assembled : Seq ctx (represents 120 121 122) := by
  have h : Seq ctx premise := Seq.top.weak.weak.weak
  have x : Seq ctx (label 120 130) := Seq.top.weak.weak
  have y : Seq ctx (label 121 131) := Seq.top.weak
  have z : Seq ctx (label 122 132) := Seq.top
  have m : Seq ctx (imp (triple 120 121 122 130 131 132) (Stage.mul 130 131 132)) :=
    ((h.second.second.second.inst 130 (by decide)).inst 131 (by decide)).inst 132 (by decide)
  have t := Tree.generalize 120 (Tree.generalize 130 forgetGuard)
  have b : Seq ctx (imp (label 121 131) (left 121 131)) :=
    ((Seq.mp.liftTree t).inst 121 (by decide)).inst 131 (by decide)
  have c : Seq ctx (imp (label 122 132) (left 122 132)) :=
    ((Seq.mp.liftTree t).inst 122 (by decide)).inst 132 (by decide)
  have p := m.mp (Seq.pair x (Seq.pair y z))
  exact Seq.witness 130 (Seq.witness 131 (Seq.witness 132
    (Seq.pair ((Seq.mp.liftTree forgetGuard).mp x)
      (Seq.pair (b.mp y) (Seq.pair (c.mp z) p)))))

private def forward : Rule premise (represents 120 121 122) := by
  have h : Seq [premise] premise := Seq.top
  have f := h.first
  have x : Seq [premise] (ex 130 (label 120 130)) :=
    Alpha.convert ((f.inst 120 (by decide)).mp h.second.first.first) (by decide)
  have y : Seq [premise] (ex 131 (label 121 131)) :=
    Alpha.convert ((f.inst 121 (by decide)).mp h.second.first.second) (by decide)
  have z : Seq [premise] (ex 132 (label 122 132)) :=
    Alpha.convert ((f.inst 122 (by decide)).mp h.second.second.first) (by decide)
  have w : Seq [premise] (represents 120 121 122) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx z.weak.weak assembled (fresh (by decide)) (by decide)
  exact w.intro.proof

def representCell : Rule Coordinates.total (all 120 (all 121 (all 122
    (imp (cell 120 121 122) (represents 120 121 122))))) := by
  let Γ := [cell 120 121 122,Coordinates.total]
  have h : Seq Γ premise := Seq.pair Seq.top.weak Seq.top
  have v := ((Seq.mp.liftTree forward).mp h).intro
  have u := Seq.gen 122 v (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide))) (fresh (by decide))).intro.proof

def down (i : Nat) := all 140 (imp (mem 140 i) (all 141 (imp (mem 141 140) (mem 141 i))))

def closed : Rule Reduction.positive (down 1) := by
  have h : Seq [Reduction.positive] Reduction.positive := Seq.top
  have d : Seq [] (all 143 (imp (Statement.inductiveAtZero.change 0 143) (down 143))) :=
    Alpha.convert (Seq.mp.liftTree First.trans) (by decide)
  have k : Seq [Reduction.positive] (imp (Statement.inductiveAtZero.change 0 1) (down 1)) :=
    d.weak.inst 1 (by decide)
  exact (k.mp h.first).intro.proof

def descend : Rule (down 1) (all 120 (all 150 (imp (inRange 120)
    (imp (succAt 150 120) (mem 150 1))))) := by
  let Γ := [succAt 150 120,inRange 120,down 1]
  have s : Seq Γ (succAt 150 120) := Seq.top
  have a : Seq Γ (inRange 120) := Seq.top.weak
  have t : Seq Γ (down 1) := Seq.top.weak.weak
  have m : Seq Γ (iff (mem 150 120) (le 150 150)) := s.inst 150 (by decide)
  have i := m.second.mp (Seq.intro (Seq.ax (.refl 150)))
  have d : Seq Γ (mem 150 1) := by
    apply Seq.raa (q := mem 150 1) _ Seq.top
    have n : Seq (neg (mem 150 1)::Γ) (neg (mem 120 1)) := by
      apply Seq.deny _ Seq.top.weak
      have k := (t.weak.weak.inst 120 (by decide)).mp
        (Seq.top : Seq (mem 120 1::neg (mem 150 1)::Γ) (mem 120 1))
      exact (k.inst 150 (by decide)).mp i.weak.weak
    exact eqMove (a.weak.mp n) i.weak rfl
  have w := Seq.gen 150 d.intro.intro (fresh (by decide))
  exact (Seq.gen 120 w (fresh (by decide))).intro.proof

private def recover : Rule (down 1) (imp (inRange 120) (imp (left 120 130) (label 120 130))) := by
  let Γ := [neg (Coordinates.atZero 120 130),left 120 130,inRange 120,down 1]
  have d : Seq Γ (down 1) := Seq.top.weak.weak.weak
  have f : Seq Γ (left 120 130) := Seq.top.weak
  have b := ((Seq.mp.liftTree descend).mp d).spec.spec.mp (Seq.top.weak.weak : Seq Γ (inRange 120))
  have r : Seq Γ (ex 150 (Coordinates.entry 150 120 130)) := by
    apply Seq.obtainEx (f.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 150 (Seq.pair (b.weak.mp Seq.top.first) Seq.top)
  have a : Seq Γ (Coordinates.positive 120 130) := Alpha.convert r (by decide)
  exact a.intro.intro.intro.intro.proof

private def bounded := conj (Table.inputs 120 121) (inRange 122)
private def args := conj (down 1) (conj Coordinates.single bounded)
private def body := conj (left 120 130) (conj (left 121 131)
  (conj (left 122 132) (Stage.mul 130 131 132)))
private def chosen := [body,ex 132 body,ex 131 (ex 132 body),represents 120 121 122,args]

private def labels : Seq chosen (triple 120 121 122 130 131 132) := by
  have h : Seq chosen args := Seq.top.weak.weak.weak.weak
  have w : Seq chosen body := Seq.top
  have k := h.second.second
  have t := Tree.generalize 120 (Tree.generalize 130 recover)
  have b : Seq chosen (imp (down 1) (imp (inRange 121) (imp (left 121 131) (label 121 131)))) :=
    ((Seq.mp.liftTree t).inst 121 (by decide)).inst 131 (by decide)
  have c : Seq chosen (imp (down 1) (imp (inRange 122) (imp (left 122 132) (label 122 132)))) :=
    ((Seq.mp.liftTree t).inst 122 (by decide)).inst 132 (by decide)
  exact Seq.pair ((((Seq.mp.liftTree recover).mp h.first).mp k.first.first).mp w.first)
    (Seq.pair (((b.mp h.first).mp k.first.second).mp w.second.first)
      (((c.mp h.first).mp k.second).mp w.second.second.first))

private def same : Seq (triple 120 121 122 81 82 83::chosen) (Stage.mul 81 82 83) := by
  let Γ := triple 120 121 122 81 82 83::chosen
  have s : Seq Γ args := Seq.top.weak.weak.weak.weak.weak
  have w : Seq Γ body := Seq.top.weak
  have a : Seq Γ (triple 120 121 122 81 82 83) := Seq.top
  have f := s.second.first
  have i := labels.weak (q := triple 120 121 122 81 82 83)
  have x := ((((f.inst 120 (by decide)).inst 130 (by decide)).inst 81 (by decide)).mp
    i.first).mp a.first
  have y := ((((f.inst 121 (by decide)).inst 131 (by decide)).inst 82 (by decide)).mp
    i.second.first).mp a.second.first
  have z := ((((f.inst 122 (by decide)).inst 132 (by decide)).inst 83 (by decide)).mp
    i.second.second).mp a.second.second
  have u : Seq Γ (Stage.mul 81 131 132) := eqMove x w.second.second.second (by decide)
  have v : Seq Γ (Stage.mul 81 82 132) := eqMove y u (by decide)
  exact eqMove z v (by decide)

def reverse : Rule args (imp (represents 120 121 122) (cell 120 121 122)) := by
  let Γ := [represents 120 121 122,args]
  have h : Seq Γ args := Seq.top.weak
  have v : Seq Γ (Table.action 120 121 122) := by
    apply Seq.obtainEx (Seq.top : Seq Γ (represents 120 121 122)) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.gen 81 _ (fresh (by decide))
    apply Seq.gen 82 _ (fresh (by decide))
    apply Seq.gen 83 _ (fresh (by decide))
    exact same.intro
  exact (Seq.pair h.second.second.first (Seq.pair h.second.second.second v)).intro.intro.proof

#check representCell
#print axioms reverse
end LTF.C.Hilbert.Readout.Cells
