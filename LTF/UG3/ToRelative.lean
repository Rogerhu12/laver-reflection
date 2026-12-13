import LTF.UG3.RaiseNames

/-! Transfer a fixed formula in its original names. The only
    restrictions are on the free parameters and availability of
    names 300 and above for the two models and the target parameters. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Relativize (rel)

def destination (p : Formula) := (((p.change 31 311).change 32 312).change 33 313).change 34 314

private def image (i : Nat) :=
  substAt 34 314 (substAt 33 313 (substAt 32 312 (substAt 31 311 i)))

variable {p : Formula}

private theorem liftLow (ok : FourFree p) :
    realize 300 1024 (fun i => raised (input i)) p = realize 300 1024 id p := by
  apply agreeAt
  intro j hj
  cases Three.slotCase j (allowedName ok hj) <;> rfl

private theorem liftHigh (ok : FourFree p) (h : p.bound ≤ 300) :
    realize 301 1024 (fun i => raised (output i)) p =
    realize 301 1024 id (destination p) := by
  have a : p.bound ≤ 311 := by omega
  have b := changedBound a 31
  have c := changedBound b 32
  have d := changedBound c 33
  let g := substAt 34 314
  let f := fun j => g (substAt 33 313 j)
  let t := fun j => f (substAt 32 312 j)
  have u := realizesChange _ 301 1024 34 314 d id g (fun _ => rfl)
  have v := realizesChange _ 301 1024 33 313 c g f (fun _ => rfl)
  have w := realizesChange _ 301 1024 32 312 b f t (fun _ => rfl)
  have z := realizesChange p 301 1024 31 311 a t image (fun _ => rfl)
  unfold destination
  rw [u,v,w,z]
  apply agreeAt
  intro j hj
  cases Three.slotCase j (allowedName ok hj) <;> rfl

private theorem highSafe (h : p.bound ≤ 300) :
    (destination p).bound ≤ 1024 ∧ unbound 301 (destination p) := by
  have a : p.bound ≤ 311 := by omega
  have b := changedBound a 31
  have c := changedBound b 32
  have d := changedBound c 33
  have e := changedBound d 34
  have t : unbound 301 p := initially (by omega)
  exact ⟨Nat.le_trans e (by decide),
    stillFree (stillFree (stillFree (stillFree t 31 311) 32 312) 33 313) 34 314⟩

def toRelative (p : Formula) (ok : FourFree p) (h : p.bound ≤ 300) :
    Rule (conj atWorlds atPairs) (iff (rel 300 p) (rel 301 (destination p))) := by
  have a := raiseNames p ok
  rw [liftLow ok,liftHigh ok h] at a
  have b := restore p (by omega : p.bound ≤ 1024) (by decide : 300 < 1024) (initially h)
  have k := highSafe h
  have c := restore (destination p) k.1 (by decide : 301 < 1024) k.2
  have d : Seq [conj atWorlds atPairs]
      (iff (realize 300 1024 id p) (realize 301 1024 id (destination p))) := ⟨a⟩
  exact (link (Seq.pair b.second.weak b.first.weak) (link d c.weak)).intro.proof

end LTF.UG3.Arity
