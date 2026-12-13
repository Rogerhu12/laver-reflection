import LTF.D.PowerVal

/-! Read a projected cell with a specified residue. Both table entries
are witnessed by the paired projection in the PA calculus. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step

variable {n : Nat} {Γ : Context n} {t : Tables n} {l k x : Address n} {z w : Term n}

private theorem readResidueCell (v : Proof Γ (cells t l k x))
    (c : Proof Γ (C t.D t.N l.hi k.hi z)) (bd : Proof Γ (.lt w t.d))
    (e : Proof Γ (residue t.d z w)) : Proof Γ (C t.d t.M l.lo k.lo w) := by
  have hi := ((entryProof t.D t.N l.hi k.hi x.hi z).closed.mp v.snd.snd).mp c
  have u := residueUnique v.fst.fst bd (largeCongr v.fst.snd.snd hi) e
  exact moveEntry v.snd.fst u

theorem residueCell (g : Proof Γ (ground t)) (h : Proof Γ (link t l))
    (b : Proof Γ (link t k)) (c : Proof Γ (C t.D t.N l.hi k.hi z))
    (bd : Proof Γ (.lt w t.d)) (e : Proof Γ (residue t.d z w)) :
    Proof Γ (C t.d t.M l.lo k.lo w) := by
  let p := upper t.lift l.lift k.lift (var 0)
  let j : Address (n+2) := ⟨var 1, var 0⟩
  let q := cells t.lift.lift l.lift.lift k.lift.lift j
  apply Proof.exE (p := p) (projectPair g h b)
  rw [entryLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [entryLift]
  exact readResidueCell (t := t.lift.lift) (l := l.lift.lift) (k := k.lift.lift)
    (x := j) (z := z.lift.lift) (w := w.lift.lift) (.here q _)
    ((raiseEntry ((raiseEntry c).more p)).more q)
    ((shiftLess ((shiftLess bd).more p)).more q)
    ((raiseResidue ((raiseResidue e).more p)).more q)

variable {s y M N r a i u : Term n}

theorem midpointCell (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (h : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨r,a⟩))
    (b : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨i,u⟩))
    (c : Proof Γ (C (two s) M a u z)) (v : Proof Γ (valueF s y z)) :
    Proof Γ (C (two (Laver.Arith.next y)) N r i (two y)) :=
  residueCell (l := ⟨r,a⟩) (k := ⟨i,u⟩) (w := two y) (z := z) g h b c
    (powerLt (selfNext y)) (residueAtValue v)

theorem nullCell (g : Proof Γ (ground (environment (Laver.Arith.next y) s N M)))
    (h : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨r,a⟩))
    (b : Proof Γ (link (environment (Laver.Arith.next y) s N M) ⟨i,u⟩))
    (c : Proof Γ (C (two s) M a u z))
    (v : Proof Γ (dividesF (two (Laver.Arith.next y)) z)) :
    Proof Γ (C (two (Laver.Arith.next y)) N r i (num 0)) :=
  residueCell (l := ⟨r,a⟩) (k := ⟨i,u⟩) (w := num 0) (z := z) g h b c
    (zeroInside g.snd.snd.fst) (residueOfDvd v)

end LTF.D.Internal.Projection
