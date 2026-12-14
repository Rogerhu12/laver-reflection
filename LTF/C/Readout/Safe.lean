import LTF.U1.Readout

/-! D04. A proposed zero in the generator row is an actual row hit.
The period test uses the strict positive interval below the threshold. -/
namespace LTF.C.Hilbert.Readout.Safe
open Formula
open Descent (I edge)
open Stage (g mul)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def zArgs := conj zero (left 125 132)

private def atZero : Rule zArgs (eq 132 I) := by
  have h : Seq [zArgs] zArgs := Seq.top
  let body := conj (succAt 150 125) (edge Orbit.Q 150 132)
  have f : Seq [zArgs] (all 150 (neg body)) := by
    apply Seq.gen 150 _ (fresh (by decide))
    have s : Seq [body,zArgs] (iff (mem 150 125) (imp (neg (mem 150 150)) (eq 150 150))) :=
      (Seq.top (p:=body)).first.inst 150 (by decide)
    have n : Seq [body,zArgs] (neg (mem 150 125)) := h.first.weak.inst 150 (by decide)
    exact Seq.deny (s.second.mp (Seq.intro (Seq.ax (.refl 150)))) n
  have r : Seq [zArgs] (neg (neg (conj zero (eq 132 I)))) :=
    Seq.deny f.weak (h.second.weak.mp Seq.top)
  exact r.dne.second.intro.proof

private def oArgs := conj Stage.origin (conj one (left 124 130))
private def oCtx := [succAt 0 124,vacuous 0,neg (eq 130 g),oArgs]

private def predZero : Seq oCtx (eq 130 g) := by
  have h : Seq oCtx oArgs := Seq.top.weak.weak.weak
  have s : Seq oCtx (succAt 0 124) := Seq.top
  have z : Seq oCtx (vacuous 0) := Seq.top.weak
  have b : Seq oCtx (iff (mem 0 124) (imp (neg (mem 0 0)) (eq 0 0))) :=
    s.inst 0 (by decide)
  have m := b.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have n : Seq oCtx (neg (conj (vacuous 124) (eq 130 I))) := by
    let a := conj (vacuous 124) (eq 130 I)
    apply Seq.deny m.weak
    exact (Seq.top : Seq (a::oCtx) a).first.inst 0 (by decide)
  apply Seq.obtainEx (h.second.second.mp n) _ (fresh (by decide)) (by decide)
  let a := conj (succAt 150 124) (edge Orbit.Q 150 130)
  let Γ := a::oCtx
  have p : Seq Γ a := Seq.top
  have u : Seq Γ (iff (mem 150 124) (imp (neg (mem 150 150)) (eq 150 150))) :=
    p.first.inst 150 (by decide)
  have v : Seq Γ (iff (mem 150 124) (imp (neg (mem 150 0)) (eq 150 0))) :=
    s.weak.inst 150 (by decide)
  have e := (v.first.mp (u.second.mp (Seq.intro (Seq.ax (.refl 150))))).mp
    (z.weak.inst 150 (by decide))
  have q : Seq Γ (edge Orbit.Q 0 130) := eqMove e p.second (by decide)
  have t : Seq Γ (imp (edge Orbit.Q 0 130) (eq 130 g)) :=
    ((h.first.weak.inst 0 (by decide)).mp z.weak).second.first.inst 130 (by decide)
  exact t.mp q

private def atOne : Rule oArgs (eq 130 g) := by
  have h : Seq [oArgs] oArgs := Seq.top
  have d : Seq [oArgs] (eq 130 g) := by
    apply Seq.raa _ h.second.first.weak
    change Seq [neg (eq 130 g),oArgs] (all 0 (imp (vacuous 0) (neg (succAt 0 124))))
    apply Seq.gen 0 _ (fresh (by decide))
    exact Seq.intro (Seq.deny predZero (Seq.top.weak.weak : Seq oCtx (neg (eq 130 g))))
  exact d.intro.proof

private def point := conj Stage.origin (conj one zero)
private def cell := conj (left 124 130) (conj (left 121 131)
  (conj (left 125 132) (mul 130 131 132)))

private def recover : Rule point (imp (represents 124 121 125) (rowHit 121)) := by
  let Δ := [represents 124 121 125,point]
  have d : Seq Δ (rowHit 121) := by
    apply Seq.obtainEx (Seq.top : Seq Δ (represents 124 121 125)) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := cell :: ex 132 cell :: ex 131 (ex 132 cell) :: Δ
    have p : Seq Γ point := Seq.top.weak.weak.weak.weak
    have c : Seq Γ cell := Seq.top
    have a := (Seq.mp.liftTree atOne).mp (Seq.pair p.first (Seq.pair p.second.first c.first))
    have b := (Seq.mp.liftTree atZero).mp (Seq.pair p.second.second c.second.second.first)
    have x : Seq Γ (mul g 131 132) := eqMove a c.second.second.second (by decide)
    have y : Seq Γ (mul g 131 I) := eqMove b x (by decide)
    apply Seq.deny (Seq.pair c.second.first y).weak
    let n := all 152 (neg (conj (left 121 152) (mul g 152 I)))
    exact (Seq.top : Seq (n::Γ) n).inst 131 (by decide)
  exact d.intro.intro.proof

private def boundArgs := conj period (le 72 71)
private def shorterIndex : Rule boundArgs (imp (mem 121 72) (mem 121 71)) := by
  let Γ := [mem 121 72,boundArgs]
  have h : Seq Γ boundArgs := Seq.top.weak
  have i : Seq Γ (mem 121 72) := Seq.top
  have a : Seq Γ (Statement.inductiveAtZero.change 0 71) := Alpha.convert h.first.first (by decide)
  have t : Seq Γ (transitive 71) := ((Seq.mp.liftTree First.trans).inst 71 (by decide)).mp a
  have b : Seq Γ (imp (mem 72 71) (all 2 (imp (mem 2 72) (mem 2 71)))) :=
    t.inst 72 (by decide)
  have c : Seq Γ (imp (mem 72 71) (mem 121 71)) := by
    apply Seq.intro
    exact ((b.weak.mp Seq.top).inst 121 (by decide)).mp i.weak
  have d : Seq Γ (mem 121 71) := by
    apply Seq.raa (q := mem 121 71) _ Seq.top
    have n : Seq (neg (mem 121 71)::Γ) (neg (mem 72 71)) :=
      Seq.deny (c.weak.weak.mp Seq.top) Seq.top.weak
    exact eqMove (h.second.weak.mp n) i.weak rfl
  exact d.intro.intro.proof

private def args := conj Stage.origin boundArgs
private def rule : Rule args safeRow := by
  have d : Seq [args] safeRow := by
    apply Seq.gen 124 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 125 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [pos 121,mem 121 72,zero,one,args]
    have h : Seq Γ args := Seq.top.weak.weak.weak.weak
    have p : Seq Γ point := Seq.pair h.first (Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak)
    have t := ((Seq.mp.liftTree shorterIndex).mp h.second).mp Seq.top.weak
    have n : Seq Γ (imp (mem 121 71) (imp (pos 121) (neg (rowHit 121)))) :=
      h.second.first.second.second.second.inst 121 (by decide)
    exact Seq.deny (((Seq.mp.liftTree recover).mp p).weak.mp Seq.top) ((n.mp t).mp Seq.top).weak
  exact d.intro.proof

def noZero : Rule sized safeRow := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have r := c.first.first.first
  have o : Seq [sized] Stage.origin := r.second.second.second.first.first.second.second
  have a : Seq [sized] args := Seq.pair o (Seq.pair c.second.second.first h.second.second.second)
  exact ((Seq.mp.liftTree rule).mp a).intro.proof

def tape : Checked (imp sized safeRow) := compile noZero

#check noZero
#print axioms tape
end LTF.C.Hilbert.Readout.Safe
