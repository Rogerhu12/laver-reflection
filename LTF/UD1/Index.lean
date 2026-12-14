import LTF.UD1.LeftValues

/-! D03. Lift the original LD square along the indexed graph. The four
outputs are chosen just once. Functionality of E identifies the repeated
entries across independently opened cells, including the inner result x. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Stage (mul elt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def raw (a b c x y z : Nat) := conj (left a x)
  (conj (left b y) (conj (left c z) (mul x y z)))
private def bc := raw 121 122 123 42 43 46
private def ab := raw 120 121 124 41 81 44
private def ac := raw 120 122 125 82 83 45
private def ax := raw 120 123 126 84 85 47
private def yz := raw 124 125 126 44 45 47
private def rules := conj Stage.ld (conj typedLeft singleLeft)
private def ctx := [ax,ac,ab,bc,rules]

private def align : Seq ctx Stage.triangle := by
  have h : Seq ctx rules := Seq.top.weak.weak.weak.weak
  have x : Seq ctx bc := Seq.top.weak.weak.weak
  have y : Seq ctx ab := Seq.top.weak.weak
  have z : Seq ctx ac := Seq.top.weak
  have s := h.second.second
  have b : Seq ctx (imp (left 121 81) (imp (left 121 42) (eq 81 42))) :=
    ((s.inst 121 (by decide)).inst 81 (by decide)).inst 42 (by decide)
  have a : Seq ctx (imp (left 120 82) (imp (left 120 41) (eq 82 41))) :=
    (s.spec.inst 82 (by decide)).inst 41 (by decide)
  have c : Seq ctx (imp (left 122 83) (imp (left 122 43) (eq 83 43))) :=
    ((s.inst 122 (by decide)).inst 83 (by decide)).inst 43 (by decide)
  have u : Seq ctx (mul 41 42 44) :=
    eqMove ((b.mp y.second.first).mp x.first) y.second.second.second (by decide)
  have v : Seq ctx (mul 41 83 45) :=
    eqMove ((a.mp z.first).mp y.first) z.second.second.second (by decide)
  have w : Seq ctx (mul 41 43 45) :=
    eqMove ((c.mp z.second.first).mp x.second.first) v (by decide)
  exact Seq.pair u (Seq.pair w x.second.second.second)

private def finish : Seq ctx (represents 124 125 126) := by
  have h : Seq ctx rules := Seq.top.weak.weak.weak.weak
  have x : Seq ctx bc := Seq.top.weak.weak.weak
  have y : Seq ctx ab := Seq.top.weak.weak
  have z : Seq ctx ac := Seq.top.weak
  have w : Seq ctx ax := Seq.top
  have a : Seq ctx (imp (left 120 84) (imp (left 120 41) (eq 84 41))) :=
    (h.second.second.spec.inst 84 (by decide)).inst 41 (by decide)
  have b : Seq ctx (imp (left 123 85) (imp (left 123 46) (eq 85 46))) :=
    ((h.second.second.inst 123 (by decide)).inst 85 (by decide)).inst 46 (by decide)
  have u : Seq ctx (mul 41 85 47) :=
    eqMove ((a.mp w.first).mp y.first) w.second.second.second (by decide)
  have v : Seq ctx (mul 41 46 47) :=
    eqMove ((b.mp w.second.first).mp x.second.second.first) u (by decide)
  have p : Seq ctx (imp (left 120 41) (elt 41)) := h.second.first.spec.inst 41 (by decide)
  have q : Seq ctx (imp (left 121 42) (elt 42)) :=
    (h.second.first.inst 121 (by decide)).inst 42 (by decide)
  have r : Seq ctx (imp (left 122 43) (elt 43)) :=
    (h.second.first.inst 122 (by decide)).inst 43 (by decide)
  have d := h.first.spec.spec.spec.mp (Seq.pair (p.mp y.first)
    (Seq.pair (q.mp x.first) (r.mp x.second.first)))
  have result := (d.spec.spec.spec.mp align).spec.mp v
  have t : Seq ctx yz := Seq.pair y.second.second.first (Seq.pair z.second.second.first
    (Seq.pair w.second.second.first result))
  exact (Seq.mp.liftTree (Alpha.sound 15 (ex 44 (ex 45 (ex 47 yz)))
    (represents 124 125 126) (by decide))).mp (Seq.witness 44 (Seq.witness 45 (Seq.witness 47 t)))

private def hideThree {Γ : List Formula} {p q : Formula} (i j k : Nat)
    (d : Seq (p::Γ) q) (a : Fresh i Γ) (b : Fresh j Γ) (c : Fresh k Γ)
    (u : q.occurs i = false) (v : q.occurs j = false) (w : q.occurs k = false) :
    Seq (ex i (ex j (ex k p))::Γ) q :=
  OpenB.hide i (OpenB.hide j (OpenB.hide k d c w) b v) a u

private def fourth : Seq [represents 120 123 126,ac,ab,bc,rules] (represents 124 125 126) := by
  have f := hideThree 84 85 47 finish (fresh (by decide)) (fresh (by decide))
    (fresh (by decide)) (by decide) (by decide) (by decide)
  have t := Alpha.sound 15 (represents 120 123 126) (ex 84 (ex 85 (ex 47 ax))) (by decide)
  exact f.intro.weak.mp ((Seq.mp.liftTree t).mp Seq.top)

private def third : Seq [represents 120 122 125,ab,bc,rules]
    (imp (represents 120 123 126) (represents 124 125 126)) := by
  have f := hideThree 82 83 45 fourth.intro (fresh (by decide)) (fresh (by decide))
    (fresh (by decide)) (by decide) (by decide) (by decide)
  have t := Alpha.sound 15 (represents 120 122 125) (ex 82 (ex 83 (ex 45 ac))) (by decide)
  exact f.intro.weak.mp ((Seq.mp.liftTree t).mp Seq.top)

private def secondCell : Seq [represents 120 121 124,bc,rules]
    (imp (represents 120 122 125) (imp (represents 120 123 126) (represents 124 125 126))) := by
  have f := hideThree 41 81 44 third.intro (fresh (by decide)) (fresh (by decide))
    (fresh (by decide)) (by decide) (by decide) (by decide)
  have t := Alpha.sound 15 (represents 120 121 124) (ex 41 (ex 81 (ex 44 ab))) (by decide)
  exact f.intro.weak.mp ((Seq.mp.liftTree t).mp Seq.top)

private def square := imp (represents 121 122 123) (imp (represents 120 121 124)
  (imp (represents 120 122 125) (imp (represents 120 123 126) (represents 124 125 126))))

private def closeSquare : Rule rules square := by
  have f := hideThree 42 43 46 secondCell.intro (fresh (by decide)) (fresh (by decide))
    (fresh (by decide)) (by decide) (by decide) (by decide)
  have t := Alpha.sound 15 (represents 121 122 123) (ex 42 (ex 43 (ex 46 bc))) (by decide)
  exact (f.intro.weak.mp ((Seq.mp.liftTree t).mp Seq.top)).intro.intro.proof

/-- Forget only the unique-output clause of D01 for choosing the four cells. -/
private def cell (i j k : Nat) := conj (mem k 70) (represents i j k)
private def products := all 120 (all 121 (imp rowCol (ex 122 (cell 120 121 122))))

private def weaken : Rule total products := by
  have h : Seq [total] total := Seq.top
  have d : Seq [total] products := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (h.spec.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 122 (Seq.pair Seq.top.first Seq.top.second.first)
  exact d.intro.proof

private def body := conj (mem 123 70) (conj (mem 124 70) (conj (mem 125 70) (conj (mem 126 70)
  (conj (represents 121 122 123) (conj (represents 120 121 124)
  (conj (represents 120 122 125) (conj (represents 120 123 126) (represents 124 125 126))))))))

private def chooseData := conj products rules
private def startCtx := [inside,chooseData]
private def cX := cell 121 122 123
private def cY := cell 120 121 124
private def cZ := cell 120 122 125
private def cW := cell 120 123 126
private def withX := cX::startCtx
private def withY := cY::withX
private def withZ := cZ::withY

private def chooseW : Seq withZ (ex 126 body) := by
  have h : Seq withZ chooseData := Seq.top.weak.weak.weak.weak
  have a : Seq withZ inside := Seq.top.weak.weak.weak
  have x : Seq withZ cX := Seq.top.weak.weak
  have y : Seq withZ cY := Seq.top.weak
  have z : Seq withZ cZ := Seq.top
  have u : Seq withZ (imp (conj (mem 120 70) (mem 123 70)) (ex 122 (cell 120 123 122))) :=
    h.first.spec.inst 123 (by decide)
  have w : Seq withZ (ex 126 cW) :=
    Alpha.convert (u.mp (Seq.pair a.first.first x.first)) (by decide)
  have q := ((((Seq.mp.liftTree closeSquare).mp h.second).mp x.second).mp y.second).mp z.second
  apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
  have e : Seq (cW::withZ) cW := Seq.top
  exact Seq.witness 126 (Seq.pair x.first.weak (Seq.pair y.first.weak (Seq.pair z.first.weak
    (Seq.pair e.first (Seq.pair x.second.weak (Seq.pair y.second.weak
    (Seq.pair z.second.weak (Seq.pair e.second (q.weak.mp e.second)))))))))

/-- Rename the output before specializing the second input to slot 122. -/
private def moveOutput : Rule (ex 122 (cell 120 121 122)) (ex 125 (cell 120 121 125)) := by
  let p := ex 122 (cell 120 121 122)
  have h : Seq [p] p := Seq.top
  have r : Seq [p] (ex 125 (cell 120 121 125)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let Γ := [cell 120 121 122,p]
    have e : Seq Γ (cell 120 121 122) := Seq.top
    apply Seq.deny e.weak
    let u := all 125 (neg (cell 120 121 125))
    exact (Seq.top : Seq (u::Γ) u).inst 122 (by decide)
  exact r.intro.proof

private def chooseZ : Seq withY (ex 125 (ex 126 body)) := by
  have h : Seq withY chooseData := Seq.top.weak.weak.weak
  have a : Seq withY inside := Seq.top.weak.weak
  have k : Seq withY (imp (conj (mem 120 70) (mem 122 70)) (ex 125 cZ)) := by
    have r : Seq withY (all 121 (imp rowCol (ex 125 (cell 120 121 125)))) :=
      (Seq.mp.liftTree (underAll 121 (underImp rowCol moveOutput))).mp h.first.spec
    exact r.inst 122 (by decide)
  exact Seq.obtainEx (k.mp (Seq.pair a.first.first a.second)) (Seq.witness 125 chooseW)
    (fresh (by decide)) (by decide)

private def chooseY : Seq withX (ex 124 (ex 125 (ex 126 body))) := by
  have h : Seq withX chooseData := Seq.top.weak.weak
  have a : Seq withX inside := Seq.top.weak
  have e : Seq withX (ex 124 cY) := Alpha.convert (h.first.spec.spec.mp a.first) (by decide)
  exact Seq.obtainEx e (Seq.witness 124 chooseZ) (fresh (by decide)) (by decide)

private def choose : Rule chooseData ld := by
  have h : Seq startCtx chooseData := Seq.top.weak
  have a : Seq startCtx inside := Seq.top
  have t : Seq startCtx (all 121 (all 122
      (imp (conj (mem 121 70) (mem 122 70)) (ex 123 cX)))) :=
    Alpha.convert h.first (by decide)
  have r := t.spec.spec
  have d := Seq.obtainEx (r.mp (Seq.pair a.first.second a.second))
    (Seq.witness 123 chooseY) (fresh (by decide)) (by decide)
  have w := Seq.gen 122 d.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 w (fresh (by decide))) (fresh (by decide))).intro.proof

/-- The indexed square requires only D01 and the original graph laws. -/
def fromTotal : Rule (conj total rules) ld := by
  have h : Seq [conj total rules] (conj total rules) := Seq.top
  exact ((Seq.mp.liftTree choose).mp
    (Seq.pair ((Seq.mp.liftTree weaken).mp h.first) h.second)).intro.proof

def distributivity (d : Rule sized total) : Rule sized ld := by
  have h : Seq [sized] sized := Seq.top
  have b := h.first.first.first.first.first
  have c := b.first.second.first
  have i := b.first.second.second.second.first.second.first
  have l := b.second.first.first.second
  have t := (Seq.mp.liftTree leftTyped).mp (Seq.pair c.first.first l.first)
  have s := (Seq.mp.liftTree leftUnique).mp (Seq.pair i l.second.first)
  have u := Seq.pair ((Seq.mp.liftTree d).mp h) (Seq.pair c.second.second.second (Seq.pair t s))
  exact ((Seq.mp.liftTree fromTotal).mp u).intro.proof

#print axioms distributivity
end LTF.UD1
