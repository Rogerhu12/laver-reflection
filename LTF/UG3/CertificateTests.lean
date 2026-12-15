import LTF.UG3.LocalTests

/-! Reduce absoluteness of a certificate to two tests. Comparisons
    are needed only under the verified rank premise, so a smaller
    level can be bounded using the same hierarchy. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same)
open Height (D j K V small i)
open Small (comparisons certificate accurate)
open Narrow (fresh)
set_option maxRecDepth 8192

def rankTests (r : Nat) (d v : Fin 140) (g : Nat) :=
  conj (sameIn r (Narrow.level d v))
    (imp (Narrow.level d v) (sameIn r (comparisons d.val g)))

def join (r : Nat) (d v : Fin 140) (b g a : Nat) :
    Rule (basic r d.val v.val b g a)
      (imp (rankTests r d v g) (sameIn r (certificate d v b g a))) := by
  let Γ := [rankTests r d v g,basic r d.val v.val b g a]
  have h : Seq Γ (basic r d.val v.val b g a) := Seq.top.weak
  have t : Seq Γ (rankTests r d v g) := Seq.top
  have c := t.second.weak.mp Seq.top
  have p := Relativize.both c h.second.second.second.weak.weak
  have q := Relativize.both (Γ := Narrow.level d v::Γ) h.second.second.first.weak p.weak
  have s := Relativize.both (Γ := Narrow.level d v::Γ) h.second.first.weak q.weak
  have u := Relativize.both (Γ := Narrow.level d v::Γ) h.first.weak s.weak
  exact (Relativize.both t.first u).intro.intro.proof

def params (r : Nat) := conj (ambient r) (conj (mem 116 r) (conj (mem 117 r) (mem 118 r)))
def verify (r : Nat) := all 119 (imp (mem 119 r) (rankTests r 116 117 119))

def lowerCorrect : Rule (params 30) (imp (verify 30) (accurate 30)) := by
  let Γ := [mem 119 30,mem small 30,verify 30,params 30]
  have t : Seq Γ (params 30) := Seq.top.weak.weak.weak
  have a : Seq Γ (verify 30) := Seq.top.weak.weak
  have p : Seq Γ (places 30 116 117 small 119 118) := Seq.pair t.first
    (Seq.pair t.second.first (Seq.pair t.second.second.first
      (Seq.pair Seq.top.weak (Seq.pair Seq.top t.second.second.second))))
  have b := (Seq.mp.liftTree lower).mp p
  have z := ((Seq.mp.liftTree (join 30 116 117 small 119 118)).mp b).mp (a.spec.mp Seq.top)
  have k := Seq.gen 119 z.intro (fresh (by decide +kernel))
  exact (Seq.gen small k.intro (fresh (by decide +kernel))).intro.intro.proof

def largerCorrect : Rule (params 91) (imp (verify 91) (accurate 91)) := by
  let Γ := [mem 119 91,mem small 91,verify 91,params 91]
  have t : Seq Γ (params 91) := Seq.top.weak.weak.weak
  have a : Seq Γ (verify 91) := Seq.top.weak.weak
  have p : Seq Γ (places 91 116 117 small 119 118) := Seq.pair t.first
    (Seq.pair t.second.first (Seq.pair t.second.second.first
      (Seq.pair Seq.top.weak (Seq.pair Seq.top t.second.second.second))))
  have b := (Seq.mp.liftTree larger).mp p
  have z := ((Seq.mp.liftTree (join 91 116 117 small 119 118)).mp b).mp (a.spec.mp Seq.top)
  have k := Seq.gen 119 z.intro (fresh (by decide +kernel))
  exact (Seq.gen small k.intro (fresh (by decide +kernel))).intro.intro.proof

def imageCorrect : Rule (places 107 i V j K Height.B)
    (imp (rankTests 107 35 40 K) (sameIn 107 Small.high)) :=
  cut image (join 107 35 40 j K Height.B)

end LTF.UG3.Inward
