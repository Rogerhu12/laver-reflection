import LTF.B.FromTape.IterateCycle
import LTF.B.FromTape.IterateLow

/-! Capture-free changes of the three free variables in a graph
comparison. One change puts the inputs at 0,1 for a value row.
The other puts the inputs at 10,31 for a nested recursion step. -/
namespace LTF.B.FromTape.Iterate.Move
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow)
open Body.Witness.Index (sound)
open Seed (compose)
open Cycle (vars)

structure Bridge (c p q r : Formula) where
  forward : Arrow c (imp p q)
  reverse : Arrow q p
  natural : Arrow c (imp p r)

abbrev High (p q : Formula) := Bridge vars p q (nat 32)
abbrev Small (p q : Formula) := Bridge Low.guard p q (Low.strong 2)

structure Shift where
  x : Nat
  i : Nat
  y : Nat
  j : Nat
  z : Nat
  k : Nat

def small : Shift := ⟨0,1,31,0,32,2⟩
def child : Shift := ⟨31,10,0,31,32,11⟩

def run (s : Shift) (p : Formula) :=
  ((p.change s.x s.i).change s.y s.j).change s.z s.k

structure Safe (s : Shift) (p : Formula) : Prop where
  first : p.allowed s.x s.i = true
  second : (p.change s.x s.i).allowed s.y s.j = true
  third : ((p.change s.x s.i).change s.y s.j).allowed s.z s.k = true

variable {s : Shift} {a b c p q r u v : Formula}

private theorem safeImp (x : Safe s p) (y : Safe s q) : Safe s (imp p q) := by
  constructor <;> simp only [change,allowed,x.first,x.second,x.third,
    y.first,y.second,y.third,Bool.true_and]

private def carry (h : Safe s p) (d : Tree p) : Tree (run s p) :=
  specialize s.z s.k (specialize s.y s.j (specialize s.x s.i d h.first) h.second) h.third

private def relocate (d : Bridge c p q r)
    (hc : Safe s c) (hp : Safe s p) (hq : Safe s q) (hr : Safe s r) :
    Bridge (run s c) (run s p) (run s q) (run s r) where
  forward := carry (safeImp hc (safeImp hp hq)) d.forward
  reverse := carry (safeImp hq hp) d.reverse
  natural := carry (safeImp hc (safeImp hp hr)) d.natural

def matchBoth (d : Bridge c p q r)
    (ep : Body.Witness.Index.indices id p = Body.Witness.Index.indices id u) (eq : Body.Witness.Index.indices id q = Body.Witness.Index.indices id v) :
    Bridge c u v r where
  forward := compose d.forward (Body.Witness.contraCov (sound ep.symm) (sound eq))
  reverse := compose (sound eq.symm) (compose d.reverse (sound ep))
  natural := compose d.natural (Body.Witness.contraCov (sound ep.symm) (Body.Witness.same _))

private theorem varsSmall : Safe small vars := ⟨by decide,by decide,by decide⟩
private theorem endSmall : Safe small (nat 32) := ⟨by decide,by decide,by decide⟩

def external (d : High p q) (hp : Safe small p) (hq : Safe small q)
    (ep : Body.Witness.Index.indices id (run small p) = Body.Witness.Index.indices id u)
    (eq : Body.Witness.Index.indices id (run small q) = Body.Witness.Index.indices id v) : Small u v :=
  matchBoth (relocate d varsSmall hp hq endSmall) ep eq

private theorem varsChild : Safe child vars := ⟨by decide,by decide,by decide⟩
private theorem endChild : Safe child (nat 32) := ⟨by decide,by decide,by decide⟩

def internal (d : High p q) (hp : Safe child p) (hq : Safe child q)
    (ep : run child p = Iterate.target u)
    (eq : run child q = v) (ok : Ready u)
    (al : Body.Witness.Index.indices id (Seed.packed (Iterate.target u)) = Body.Witness.Index.indices id (samples u)) :
    Cycle.Operation u v := by
  have w := relocate d varsChild hp hq endChild
  rw [ep,eq] at w
  exact ⟨ok,sound al,w.forward,w.natural,w.reverse⟩

def recurse (z : Cycle.SeedData a b) (op : Cycle.Operation p q) (n : Cycle.Names b q)
    (ep : Body.Witness.Index.indices id (Cycle.original a p) = Body.Witness.Index.indices id u)
    (eq : Body.Witness.Index.indices id (Cycle.implementation b q) = Body.Witness.Index.indices id v) : High u v := by
  let d := Cycle.forward z op n
  have h : Seq [Cycle.original a p,vars] vars := Seq.top.weak
  have t := ((Seq.mp.liftTree d).mp h).mp Seq.top
  let w : High (Cycle.original a p) (Cycle.implementation b q) :=
    ⟨t.first.intro.intro.proof,Cycle.reverse z op n,t.second.intro.intro.proof⟩
  exact matchBoth w ep eq

def converse (d : Small p q) : Arrow Low.guard (imp q p) := by
  have h : Seq [Low.guard] (imp q p) := Seq.mp.liftTree d.reverse
  exact h.intro.proof

end LTF.B.FromTape.Iterate.Move
