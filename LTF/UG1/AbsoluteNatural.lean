import LTF.UG1.AbsolutePair

/-! Naturality is absolute in a transitive set containing omega.
For the forward direction guard the induction by external naturality.
For the converse test the internal formula on omega itself. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

def natAt (x : Nat) := Statement.inductiveAtZero.change 0 x
def omega (u : Nat) := ex 68 (conj (mem 68 u) (all 69 (iff (mem 69 68) (natAt 69))))
def ambient (u : Nat) := conj (Endpoint.trans u) (conj (omega u) (LevelQuery.cells u))
def checked (p : Formula) (x : Nat) :=
  conj (imp p (conj (mem x 30) (Rel p 30))) (imp (mem x 30) (imp (Rel p 30) p))

def vacuity : Rule (Endpoint.trans 30)
    (all 4 (imp (mem 4 30) (iff (vacuous 4) (Rel (vacuous 4) 30)))) := by
  let Δ := [mem 4 30,Endpoint.trans 30]
  have h : Seq Δ (Endpoint.trans 30) := Seq.top.weak
  have d : Seq Δ (imp (mem 4 30) (all 41 (imp (mem 41 4) (mem 41 30)))) :=
    h.inst 4 (by decide +kernel)
  have u : Seq Δ (imp (mem 7 4) (mem 7 30)) := (d.mp Seq.top).inst 7 (by decide +kernel)
  have a : Seq Δ (imp (vacuous 4) (Rel (vacuous 4) 30)) := by
    apply Seq.intro
    apply Seq.gen 7 _ (fresh (by decide +kernel))
    exact Seq.intro (Seq.top (p := vacuous 4)).spec.weak
  have b : Seq Δ (imp (Rel (vacuous 4) 30) (vacuous 4)) := by
    apply Seq.intro
    apply Seq.gen 7 _ (fresh (by decide +kernel))
    have w : Seq (Rel (vacuous 4) 30::Δ) (Rel (vacuous 4) 30) := Seq.top
    exact Seq.deny Seq.top (w.spec.weak.mp (u.weak.weak.mp Seq.top))
  exact (Seq.gen 4 (Seq.pair a b).intro (fresh (by decide +kernel))).intro.proof

def stepAbs : Rule (Endpoint.trans 30) (all 4 (all 5 (imp (points 4 5)
    (iff (succAt 4 5) (Rel (succAt 4 5) 30))))) := by
  let Δ := [points 4 5,Endpoint.trans 30]
  have h : Seq Δ (Endpoint.trans 30) := Seq.top.weak
  have x : Seq Δ (imp (mem 4 30) (all 41 (imp (mem 41 4) (mem 41 30)))) :=
    h.inst 4 (by decide +kernel)
  have y : Seq Δ (imp (mem 5 30) (all 41 (imp (mem 41 5) (mem 41 30)))) :=
    h.inst 5 (by decide +kernel)
  have a : Seq Δ (imp (mem 7 4) (mem 7 30)) := (x.mp Seq.top.first).inst 7 (by decide +kernel)
  have b : Seq Δ (imp (mem 7 5) (mem 7 30)) := (y.mp Seq.top.second).inst 7 (by decide +kernel)
  have f : Seq Δ (imp (succAt 4 5) (Rel (succAt 4 5) 30)) := by
    apply Seq.intro
    apply Seq.gen 7 _ (fresh (by decide +kernel))
    exact Seq.intro (Seq.top (p := succAt 4 5)).spec.weak
  let r := imp (neg (mem 7 4)) (eq 7 4)
  have c : Seq (r::Δ) (mem 7 30) := by
    let Θ := neg (mem 7 30)::r::Δ
    have n : Seq Θ (neg (mem 7 30)) := Seq.top
    have v : Seq Θ r := Seq.top.weak
    have m := v.mp (Seq.deny (a.weak.weak.weak.mp Seq.top) n.weak)
    have t : Seq Θ (points 4 5) := Seq.top.weak.weak
    exact Seq.raa t.first (eqMove m n rfl)
  have g : Seq Δ (imp (Rel (succAt 4 5) 30) (succAt 4 5)) := by
    have k : Seq (Rel (succAt 4 5) 30::Δ) (Rel (succAt 4 5) 30) := Seq.top
    apply Seq.intro
    apply Seq.gen 7 _ (fresh (by decide +kernel))
    exact Seq.pair (Seq.intro ((k.spec.weak.mp (b.weak.weak.mp Seq.top)).first.mp Seq.top))
      (Seq.intro ((k.spec.weak.mp (c.intro.weak.weak.mp Seq.top)).second.mp Seq.top))
  have t := Seq.gen 5 (Seq.pair f g).intro (fresh (by decide +kernel))
  exact (Seq.gen 4 t (fresh (by decide +kernel))).intro.proof

private def hypothesis := conj (Endpoint.trans 30) (omega 30)
private def spec := all 69 (iff (mem 69 68) (natAt 69))
private def desc := conj (mem 68 30) spec
private def ctx := [desc,hypothesis]
private def initial := all 4 (imp (vacuous 4) (mem 4 3))
private def later := all 4 (imp (mem 4 3) (all 5 (imp (succAt 4 5) (mem 5 3))))
private def given := [Rel later 30,Rel initial 30,mem 3 30]

private def known : Seq ctx (all 69 (imp (natAt 69) (mem 69 30))) := by
  have h : Seq ctx hypothesis := Seq.top.weak
  have w : Seq ctx desc := Seq.top
  have s : Seq ctx (imp (mem 68 30) (all 41 (imp (mem 41 68) (mem 41 30)))) :=
    h.first.inst 68 (by decide +kernel)
  have v : Seq ctx (imp (mem 69 68) (mem 69 30)) := (s.mp w.first).inst 69 (by decide +kernel)
  exact Seq.gen 69 (Seq.intro (v.weak.mp (w.second.spec.second.weak.mp Seq.top))) (fresh (by decide +kernel))

private def assm := given ++ ctx

private def guardBase : Seq assm (Induction.base (mem 0 3)) := by
  have k : Seq assm hypothesis := Seq.top.weak.weak.weak.weak
  have v : Seq assm (Rel initial 30) := Seq.top.weak
  have u : Seq assm (imp (natAt 4) (mem 4 30)) := known.weak.weak.weak.inst 4 (by decide +kernel)
  have z : Seq assm (imp (mem 4 30) (iff (vacuous 4) (Rel (vacuous 4) 30))) :=
    ((Seq.mp.liftTree vacuity).mp k.first).spec
  apply Seq.gen 4 _ (fresh (by decide +kernel))
  apply Seq.intro
  have b : Seq (vacuous 4::assm) (natAt 4) := (Seq.mp.liftTree Induction.natBase).spec.mp Seq.top
  have i := u.weak.mp b
  exact (v.spec.weak.mp i).mp ((z.weak.mp i).first.mp Seq.top)

private def guardStep : Seq assm (Induction.onNaturals (mem 0 3)) := by
  have k : Seq assm hypothesis := Seq.top.weak.weak.weak.weak
  have v : Seq assm (Rel later 30) := Seq.top
  have x : Seq assm (imp (natAt 4) (mem 4 30)) := known.weak.weak.weak.inst 4 (by decide +kernel)
  have y : Seq assm (imp (natAt 5) (mem 5 30)) := known.weak.weak.weak.inst 5 (by decide +kernel)
  have z := ((Seq.mp.liftTree stepAbs).mp k.first).spec.spec
  let Δ := succAt 4 5::mem 4 3::natAt 4::assm
  have a : Seq Δ (natAt 4) := Seq.top.weak.weak
  have b : Seq Δ (natAt 5) := ((Seq.mp.liftTree Induction.natStep).spec.mp a).spec.mp Seq.top
  have i := x.weak.weak.weak.mp a
  have j := y.weak.weak.weak.mp b
  have s := (z.weak.weak.weak.mp (Seq.pair i j)).first.mp (Seq.top : Seq Δ (succAt 4 5))
  have r := (((v.spec.weak.weak.weak.mp i).mp Seq.top.weak).spec.mp j).mp s
  have t := Seq.gen 5 r.intro (fresh (by decide +kernel))
  exact Seq.gen 4 t.intro.intro (fresh (by decide +kernel))

private def forward : Seq ctx (imp (natAt 6) (conj (mem 6 30) (Rel (natAt 6) 30))) := by
  have k := Induction.guardedProof (mem 0 3) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have r := ((Seq.mp.liftTree k).mp guardBase).mp guardStep
  have a : Seq assm (imp (natAt 6) (mem 6 3)) := r.inst 6 (by decide +kernel)
  have u : Seq ctx (imp (natAt 6) (mem 6 30)) := known.inst 6 (by decide +kernel)
  apply Seq.intro
  apply Seq.pair (u.weak.mp Seq.top)
  apply Seq.gen 3 _ (fresh (by decide +kernel))
  have y := a.intro.intro.intro
  exact Seq.intro (Seq.intro (Seq.intro
    ((((y.weak.weak.weak.weak.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top).mp
      Seq.top.weak.weak.weak)))

private def reverse : Seq ctx (imp (mem 6 30) (imp (Rel (natAt 6) 30) (natAt 6))) := by
  have w : Seq ctx desc := Seq.top
  have k : Seq ctx hypothesis := Seq.top.weak
  have x : Seq ctx (iff (mem 4 68) (natAt 4)) := w.second.inst 4 (by decide +kernel)
  have y : Seq ctx (iff (mem 5 68) (natAt 5)) := w.second.inst 5 (by decide +kernel)
  have l : Seq ctx (iff (mem 6 68) (natAt 6)) := w.second.inst 6 (by decide +kernel)
  have v := ((Seq.mp.liftTree vacuity).mp k.first).spec
  have s := ((Seq.mp.liftTree stepAbs).mp k.first).spec.spec
  have b : Seq ctx (all 4 (imp (mem 4 30) (imp (Rel (vacuous 4) 30) (mem 4 68)))) := by
    apply Seq.gen 4 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    have t := (v.weak.weak.mp (Seq.top.weak :
      Seq (Rel (vacuous 4) 30::mem 4 30::ctx) (mem 4 30))).second.mp Seq.top
    exact x.second.weak.weak.mp ((Seq.mp.liftTree Induction.natBase).spec.mp t)
  have d : Seq ctx (all 4 (imp (mem 4 30) (imp (mem 4 68)
      (all 5 (imp (mem 5 30) (imp (Rel (succAt 4 5) 30) (mem 5 68))))))) := by
    let Δ := Rel (succAt 4 5) 30::mem 5 30::mem 4 68::mem 4 30::ctx
    have e : Seq Δ (points 4 5) := Seq.pair Seq.top.weak.weak.weak Seq.top.weak
    have z := (s.weak.weak.weak.weak.mp e).second.mp (Seq.top : Seq Δ (Rel (succAt 4 5) 30))
    have a := x.first.weak.weak.weak.weak.mp (Seq.top.weak.weak : Seq Δ (mem 4 68))
    have n := ((Seq.mp.liftTree Induction.natStep).spec.mp a).spec.mp z
    have j := Seq.gen 5 (y.second.weak.weak.weak.weak.mp n).intro.intro (fresh (by decide +kernel))
    exact Seq.gen 4 j.intro.intro (fresh (by decide +kernel))
  let Δ := Rel (natAt 6) 30::mem 6 30::ctx
  have m : Seq Δ (Rel (natAt 6) 30) := Seq.top
  have t : Seq Δ (imp (mem 68 30) (imp (all 4 (imp (mem 4 30)
      (imp (Rel (vacuous 4) 30) (mem 4 68)))) (imp (all 4 (imp (mem 4 30)
      (imp (mem 4 68) (all 5 (imp (mem 5 30) (imp (Rel (succAt 4 5) 30) (mem 5 68)))))))
      (mem 6 68)))) := m.inst 68 (by decide +kernel)
  exact (l.first.weak.weak.mp (((t.mp w.first.weak.weak).mp b.weak.weak).mp
    d.weak.weak)).intro.intro

def natural : Rule (conj (Endpoint.trans 30) (omega 30))
    (all 6 (checked (natAt 6) 6)) := by
  have h : Seq [hypothesis] hypothesis := Seq.top
  have v : Seq [hypothesis] (checked (natAt 6) 6) :=
    Seq.obtainEx h.second (Seq.pair forward reverse) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 6 v (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
