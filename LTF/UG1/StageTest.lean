import LTF.UG1.StageUnique
import LTF.UG1.AbsoluteLookup

/-! The predecessor test in the rank recursion is absolute on a
transitive, subset-closed domain containing the hierarchy. In particular
the external test itself implies the tested set lies in the domain. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Limit (fresh)
set_option maxRecDepth 16384

namespace Compare
open Absolute.Local (entries atEntry wit unpack points)
open RankRule (sub)

def closedUnder (u : Nat) := conj (Endpoint.trans u) (LevelSubset.result.change 31 u)
def hyp := conj (closedUnder 30) (mem 52 30)
def term := conj (mem 2 1) (conj (query 52 2 13) (sub 15 13))
def prior := ex 2 (ex 13 term)
def law := all 15 (iff (mem 15 3) prior)

def down : Rule (Endpoint.trans 30) (imp (mem 15 30)
    (imp (Fixed.Rel (sub 15 13) 30) (sub 15 13))) := by
  let Γ := [mem 16 15,Fixed.Rel (sub 15 13) 30,mem 15 30,Endpoint.trans 30]
  have t : Seq Γ (Endpoint.trans 30) := Seq.top.weak.weak.weak
  have d : Seq Γ (imp (mem 15 30) (all 41 (imp (mem 41 15) (mem 41 30)))) :=
    t.inst 15 (by decide +kernel)
  have k : Seq Γ (imp (mem 16 15) (mem 16 30)) :=
    (d.mp Seq.top.weak.weak).inst 16 (by decide +kernel)
  have s : Seq Γ (Fixed.Rel (sub 15 13) 30) := Seq.top.weak
  have g := (s.spec.mp (k.mp Seq.top)).mp Seq.top
  exact (Seq.gen 16 g.intro (fresh (by decide +kernel))).intro.intro.intro.proof

def priorIn : Rule hyp (imp prior (conj (mem 15 30) (Fixed.Rel prior 30))) := by
  let Γ := [term,ex 13 term,prior,hyp]
  have t : Seq Γ term := Seq.top
  have h : Seq Γ hyp := Seq.top.weak.weak.weak
  have r : Seq Γ (atEntry 52 2 13) :=
    ((((Seq.mp.liftTree entries).mp h.first.first).inst 52 (by decide +kernel)).inst 2
      (by decide +kernel)).inst 13 (by decide +kernel)
  have b := ((r.mp h.second).first.mp t.second.first)
  have s : Seq Γ (imp (mem 13 30) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 13))) (mem 33 30)))) :=
    h.first.second.inst 13 (by decide +kernel)
  have u : Seq Γ (imp (all 34 (imp (mem 34 15) (mem 34 13))) (mem 15 30)) :=
    (s.mp b.first.second).inst 15 (by decide +kernel)
  have m := u.mp (Alpha.convert t.second.second (by decide +kernel))
  have c : Seq Γ (Fixed.Rel (sub 15 13) 30) :=
    Seq.gen 16 t.second.second.spec.weak.intro (fresh (by decide +kernel))
  have w : Seq Γ (Fixed.Rel prior 30) :=
    wit b.first.first (wit b.first.second (Seq.pair t.first (Seq.pair b.second c)))
  have z : Seq [prior,hyp] (conj (mem 15 30) (Fixed.Rel prior 30)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx Seq.top (Seq.pair m w) (fresh (by decide +kernel)) (by decide +kernel)
  exact z.intro.intro.proof

def priorOut : Rule hyp (imp (mem 15 30) (imp (Fixed.Rel prior 30) prior)) := by
  let a := conj (mem 2 30) (Fixed.Rel (ex 13 term) 30)
  let b := conj (mem 13 30) (Fixed.Rel term 30)
  let Γ := [b,a,Fixed.Rel prior 30,mem 15 30,hyp]
  have t : Seq Γ b := Seq.top
  have h : Seq Γ hyp := Seq.top.weak.weak.weak.weak
  have r : Seq Γ (atEntry 52 2 13) :=
    ((((Seq.mp.liftTree entries).mp h.first.first).inst 52 (by decide +kernel)).inst 2
      (by decide +kernel)).inst 13 (by decide +kernel)
  have x := (((r.mp h.second).second.mp (Seq.pair Seq.top.weak.first t.first)).mp
    t.second.second.first)
  have y := (((Seq.mp.liftTree down).mp h.first.first).mp Seq.top.weak.weak.weak).mp
    t.second.second.second
  have w : Seq Γ prior :=
    Seq.witness 2 (Seq.witness 13 (Seq.pair t.second.first (Seq.pair x y)))
  have z : Seq [Fixed.Rel prior 30,mem 15 30,hyp] prior := by
    apply unpack Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact unpack Seq.top.second w (fresh (by decide +kernel)) (by decide +kernel)
  exact z.intro.intro.intro.proof

def forward : Rule hyp (imp law (Fixed.Rel law 30)) := by
  let Γ := [mem 15 30,law,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak
  have d : Seq Γ law := Seq.top.weak
  have p := (Seq.mp.liftTree priorIn).mp h
  have q := ((Seq.mp.liftTree priorOut).mp h).mp (Seq.top : Seq Γ (mem 15 30))
  have f := Seq.intro (p.weak.mp (d.spec.first.weak.mp Seq.top)).second
  have g := Seq.intro (d.spec.second.weak.mp (q.weak.mp Seq.top))
  exact (Seq.gen 15 (Seq.pair f g).intro (fresh (by decide +kernel))).intro.intro.proof

def reverse : Rule hyp (imp (mem 3 30) (imp (Fixed.Rel law 30) law)) := by
  let Γ := [Fixed.Rel law 30,mem 3 30,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak
  have d : Seq Γ (Fixed.Rel law 30) := Seq.top
  have t : Seq Γ (imp (mem 3 30) (all 41 (imp (mem 41 3) (mem 41 30)))) :=
    h.first.first.inst 3 (by decide +kernel)
  have k : Seq Γ (imp (mem 15 3) (mem 15 30)) :=
    (t.mp Seq.top.weak).inst 15 (by decide +kernel)
  have p := (Seq.mp.liftTree priorIn).mp h
  have q := (Seq.mp.liftTree priorOut).mp h
  have m := k.weak.mp Seq.top
  have f := Seq.intro ((q.weak.mp m).mp ((d.spec.weak.mp m).first.mp Seq.top))
  have b := p.weak.mp Seq.top
  have g := Seq.intro ((d.spec.weak.mp b.first).second.mp b.second)
  exact (Seq.gen 15 (Seq.pair f g) (fresh (by decide +kernel))).intro.intro.intro.proof

end Compare
end LTF.UG1.Stage
