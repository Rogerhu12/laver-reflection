import LTF.UG1.AbsoluteClauses
import LTF.UG1.AbsoluteContain
import LTF.UG1.IncludeDefs

/-! Tarski at the slots used by the inclusion predicate. Both changes
of bound variables are discharged by the syntactic alpha checker. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open OpenB (read)
open LTF.UG1.Rel (fastConvert)

def tarski := Include.truth

private def transferAt := imp (conj (basis 30) (conj (mem 102 30)
  (conj (mem 103 30) (conj (mem 60 30) (mem 104 30)))))
  (iff (tarski 60 104) (here (tarski 60 104)))

private def verified : Tree transferAt := by
  let u := Tree.generalize 100 (Tree.generalize 101 (Tree.generalize 70
    (Tree.generalize 86 transfer)))
  let p := all 100 (all 101 (all 70 (all 86 (imp base (iff normalized (here normalized))))))
  let q := all 102 (all 103 (all 60 (all 104 transferAt)))
  have a : Seq [] q :=
    ⟨(FastAlpha.convert (max p.bound q.bound) p q (by decide +kernel)).mp u⟩
  exact a.spec.spec.spec.spec.proof

def absolute : Rule (basis 30) (all 60 (all 104 (imp (mem 102 30) (imp (mem 103 30)
    (imp (mem 60 30) (imp (mem 104 30)
      (iff (tarski 60 104) (Fixed.Rel (tarski 60 104) 30)))))))) := by
  let Γ := [mem 104 30,mem 60 30,mem 103 30,mem 102 30,basis 30]
  have h : Seq Γ (basis 30) := Seq.top.weak.weak.weak.weak
  have t := (Seq.mp.liftTree verified).mp (Seq.pair h (Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  have x := Seq.gen 104 t.intro.intro.intro.intro (clearSlots (by decide +kernel))
  exact (Seq.gen 60 x (clearSlots (by decide +kernel))).intro.proof

private def bounded := all 0 (imp (mem 0 104) (ex 54 (ex 55
  (conj (mem 54 103) (conj (Tuple.maps 55 102 60) (op 0 54 55))))))
private def containment := imp (closure 30) (imp (conj (mem 102 30)
  (conj (mem 60 30) (mem 103 30))) (imp bounded (mem 104 30)))

private def boundedAt : Tree containment := by
  let u := Tree.generalize 31 (Tree.generalize 100 (Tree.generalize 30
    (Tree.generalize 101 (Tree.generalize 102 contains))))
  have t : Seq [] (all 30 (all 102 (all 60 (all 103 (all 104 containment))))) :=
    fastConvert (Seq.mp.liftTree u) (by decide +kernel)
  exact t.spec.spec.spec.spec.spec.proof

def contained : Rule (closure 30) (all 60 (all 104 (imp (mem 102 30)
    (imp (mem 103 30) (imp (mem 60 30) (imp (tarski 60 104) (mem 104 30))))))) := by
  let Γ := [tarski 60 104,mem 60 30,mem 103 30,mem 102 30,closure 30]
  have h : Seq Γ (closure 30) := Seq.top.weak.weak.weak.weak
  have d : Seq Γ (tarski 60 104) := Seq.top
  have v : Seq Γ bounded := fastConvert d.first (by decide +kernel)
  have t := (((Seq.mp.liftTree boundedAt).mp h).mp (Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak Seq.top.weak.weak))).mp v
  have x := Seq.gen 104 t.intro.intro.intro.intro (clearSlots (by decide +kernel))
  exact (Seq.gen 60 x (clearSlots (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Truth
