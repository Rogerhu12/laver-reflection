import LTF.UG3.LiftMap
import LTF.UG3.Relativize

/-! Separate comparison of the two structures from absoluteness
    at either end. The graph and height are both quantified in the
    object language before using the reverse implication. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Height (D small)
open Relativize (rel someIn witnessAt useWitness)
open Narrow (fresh)
set_option maxRecDepth 8192

def localExists (r : Nat) := someIn r small (someIn r 119 (rel r low))
def accurate (r : Nat) := all small (imp (mem small r)
  (all 119 (imp (mem 119 r) (iff low (rel r low)))))
def reverseTest := imp (localExists 91) (localExists D)

private def enterLarge : Rule (accurate 91) (imp (existsIn 91) (localExists 91)) := by
  let Γ := [body 91,accurate 91]
  have h : Seq Γ (body 91) := Seq.top
  have a : Seq Γ (accurate 91) := Seq.top.weak
  have t := ((a.spec.mp h.first).spec.mp h.second.first).first.mp h.second.second
  have w : Seq Γ (localExists 91) := witnessAt h.first (witnessAt h.second.first t)
  exact (Height.unpack [small,119] w (by decide +kernel)).intro.intro.proof

private def readSmall : Rule (accurate D) (imp (localExists D) (existsIn D)) := by
  let Γ := [localExists D,accurate D]
  have v : Seq Γ (localExists D) := Seq.top
  have t : Seq Γ (existsIn D) := by
    apply useWitness v _ (fresh (by decide +kernel)) (by decide +kernel)
    apply useWitness Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := rel D low :: mem 119 D :: someIn D 119 (rel D low) :: mem small D :: Γ
    have a : Seq Δ (accurate D) := Seq.top.weak.weak.weak.weak.weak
    have p : Seq Δ (mem small D) := Seq.top.weak.weak.weak
    have q : Seq Δ (mem 119 D) := Seq.top.weak
    have w := ((a.spec.mp p).spec.mp q).second.mp Seq.top
    exact Seq.witness small (Seq.witness 119 (Seq.pair p (Seq.pair q w)))
  exact t.intro.intro.proof

def down : Rule (accurate 91) (imp (accurate D) (imp reverseTest reflectAt)) := by
  let Γ := [existsIn 91,reverseTest,accurate D,accurate 91]
  have r : Seq Γ reverseTest := Seq.top.weak
  have s : Seq Γ (localExists 91) := ((Seq.mp.liftTree enterLarge).mp Seq.top.weak.weak.weak).mp Seq.top
  exact (((Seq.mp.liftTree readSmall).mp Seq.top.weak.weak).mp (r.mp s)).intro.intro.intro.intro.proof

def moves := all small (all 119 (imp imagePositions
  (all Height.j (all Height.K (all Height.V (imp images
    (imp (rel D low) (rel 107 high))))))))
def output := all small (all 119 (imp imagePositions
  (all Height.j (all Height.K (all Height.V (imp images
    (imp (rel 107 high) high)))))))

def up : Rule (mem 117 D) (imp (accurate D) (imp moves (imp output preserves))) := by
  let Γ := [images,body D,output,moves,accurate D,mem 117 D]
  have p : Seq Γ (body D) := Seq.top.weak
  have h : Seq Γ output := Seq.top.weak.weak
  have f : Seq Γ moves := Seq.top.weak.weak.weak
  have a : Seq Γ (accurate D) := Seq.top.weak.weak.weak.weak
  have y : Seq Γ imagePositions := Seq.pair p.first (Seq.pair p.second.first Seq.top.weak.weak.weak.weak.weak)
  have s := ((a.spec.mp p.first).spec.mp p.second.first).first.mp p.second.second
  have u := ((f.spec.spec.mp y).spec.spec.spec.mp Seq.top).mp s
  have v := ((h.spec.spec.mp y).spec.spec.spec.mp Seq.top).mp u
  have w := Seq.gen Height.V v.intro (fresh (by decide +kernel))
  have x := Seq.gen Height.K w (fresh (by decide +kernel))
  have z := Seq.gen Height.j x (fresh (by decide +kernel))
  have k := Seq.gen 119 z.intro (fresh (by decide +kernel))
  exact (Seq.gen small k (fresh (by decide +kernel))).intro.intro.intro.intro.proof

end LTF.UG3.Small
