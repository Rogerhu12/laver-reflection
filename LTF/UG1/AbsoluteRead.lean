import LTF.UG1.AbsoluteMaps
import LTF.UG1.AbsoluteTuple
import LTF.UG1.AbsoluteTags
import LTF.UG1.RelClauses

/-! Absolute truth tests for atomic evaluations and updates. An external
query of a graph in the transitive set supplies both coordinate bounds,
even if neither bound appeared in the premise. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Local (entries points test atEntry wit unpack mapsAbs atMap)
open LTF.UG1.Rel.RelSyntax (lookup off update quantify)
open LTF.UG1.Rel (fastConvert)

def here (p : Formula) := Fixed.Rel p 30
def basis (u : Nat) := conj (Local.ambient u) (Envelope.allCuts u)
def base := conj (basis 30) (conj (mem 100 30) (conj (mem 101 30)
  (conj (mem 70 30) (mem 86 30))))
def ctx := [mem 47 30,base]
def outer : Seq ctx base := Seq.top.weak
def trans : Seq ctx (Endpoint.trans 30) := outer.first.first.first
def reads := all 63 (all 64 (all 65 (atEntry 63 64 65)))
def rules : Seq ctx reads := (Seq.mp.liftTree entries).mp trans

variable {Γ : List Formula} {p q x y : Formula}

def combine (a : Seq Γ (iff p x)) (b : Seq Γ (iff q y)) : Seq Γ (iff (conj p q) (conj x y)) :=
  Seq.pair (Seq.intro (Seq.pair (a.first.weak.mp Seq.top.first) (b.first.weak.mp Seq.top.second)))
    (Seq.intro (Seq.pair (a.second.weak.mp Seq.top.first) (b.second.weak.mp Seq.top.second)))

def conditional (a : Seq Γ (iff p x)) (b : Seq Γ (iff q y)) : Seq Γ (iff (imp p q) (imp x y)) := by
  have f : Seq (x::imp p q::Γ) (imp p q) := Seq.top.weak
  have g : Seq (p::imp x y::Γ) (imp x y) := Seq.top.weak
  exact Seq.pair (Seq.intro (Seq.intro (b.first.weak.weak.mp
    (f.mp (a.second.weak.weak.mp Seq.top)))))
    (Seq.intro (Seq.intro (b.second.weak.weak.mp (g.mp (a.first.weak.weak.mp Seq.top)))))

def equivalent (a : Seq Γ (iff p x)) (b : Seq Γ (iff q y)) :
    Seq Γ (iff (iff p q) (iff x y)) :=
  combine (conditional a b) (conditional b a)

def reverseNeg (a : Seq Γ (iff p x)) : Seq Γ (iff (neg p) (neg x)) :=
  Seq.pair (Seq.intro (Seq.deny (a.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (a.first.weak.weak.mp Seq.top) Seq.top.weak))

def fromQuery {f i j : Nat} (h : Seq Γ (atEntry f i j)) (m : Seq Γ (mem f 30))
    (n : Seq Γ (mem i 30)) (v : Seq Γ (mem j 30)) :
    Seq Γ (iff (query f i j) (here (query f i j))) := by
  have q := h.mp m
  exact Seq.pair (Seq.intro (q.first.weak.mp Seq.top).second) (q.second.mp (Seq.pair n v))

def map47 : Seq ctx (iff (Tuple.maps 47 100 70) (here (Tuple.maps 47 100 70))) := by
  have r : Seq ctx (atMap 47 100 70) :=
    ((((Seq.mp.liftTree mapsAbs).mp trans).inst 47 (by decide +kernel)).inst 100 (by decide +kernel)).inst 70 (by decide +kernel)
  exact (r.mp Seq.top).mp outer.second.first

def mapsIn : Rule base (imp (Tuple.maps 47 100 70) (mem 47 30)) := by
  have h : Seq [base] base := Seq.top
  have t : Seq [base] (tuple 30 100 70 47) :=
    ((((Seq.mp.liftTree tupleIn).inst 30 (by decide +kernel)).inst 100 (by decide +kernel)).inst 70
      (by decide +kernel)).inst 47 (by decide +kernel)
  exact (((t.mp h.first.second).mp h.second.first).mp h.second.second.second.first).intro.proof

private def value (a : Formula) := conj (query 47 54 45) (conj (query 47 55 46) a)
private def readX : Seq ctx (test (query 47 54 45) 54 45) := by
  have r : Seq ctx (atEntry 47 54 45) :=
    ((rules.inst 47 (by decide +kernel)).inst 54 (by decide +kernel)).inst 45 (by decide +kernel)
  exact r.mp Seq.top
private def readY : Seq ctx (test (query 47 55 46) 55 46) := by
  have r : Seq ctx (atEntry 47 55 46) :=
    ((rules.inst 47 (by decide +kernel)).inst 55 (by decide +kernel)).inst 46 (by decide +kernel)
  exact r.mp Seq.top

private def changeSeq (h : p = q) (d : Seq Γ p) : Seq Γ q := by
  cases h
  exact d

def atomicValue (a : Formula) (ha : here a = a) : Seq ctx (imp (points 54 55)
    (iff (lookup 47 a) (here (lookup 47 a)))) := by
  let Δ := points 54 55::ctx
  have d : Seq Δ (points 54 55) := Seq.top
  have l : Seq (lookup 47 a::Δ) (here (lookup 47 a)) := by
    apply Seq.obtainEx Seq.top _ _ _
    · apply Seq.obtainEx Seq.top _ _ _
      · let z := value a
        have g : Seq (z::ex 46 z::lookup 47 a::Δ) z := Seq.top
        have m := readX.first.weak.weak.weak.weak.mp g.first
        have n := readY.first.weak.weak.weak.weak.mp g.second.first
        have k : Seq (z::ex 46 z::lookup 47 a::Δ) (here a) := changeSeq ha.symm g.second.second
        exact wit m.first.second (wit n.first.second (Seq.pair m.second (Seq.pair n.second k)))
      · have f : Fresh 46 Δ := clearSlots (by decide +kernel)
        exact (f.cons (by simp [lookup,ex,occurs])).cons (by simp [ex,occurs])
      · simp [here,lookup,Fixed.Rel,ex,occurs]
    · have f : Fresh 45 Δ := clearSlots (by decide +kernel)
      exact f.cons (by simp [lookup,ex,occurs])
    · simp [here,lookup,Fixed.Rel,ex,occurs]
  have r : Seq (here (lookup 47 a)::Δ) (lookup 47 a) := by
    let p := conj (mem 45 30) (here (ex 46 (value a)))
    let q := conj (mem 46 30) (here (value a))
    apply unpack (Seq.top : Seq (here (lookup 47 a)::Δ) (here (lookup 47 a))) _ _ _
    · have v : Seq (p::here (lookup 47 a)::Δ) p := Seq.top
      apply unpack v.second _ _ _
      · have w : Seq (q::p::here (lookup 47 a)::Δ) q := Seq.top
        have x := (readX.second.weak.weak.weak.weak.mp (Seq.pair d.first.weak.weak.weak
          v.first.weak)).mp w.second.first
        have y := (readY.second.weak.weak.weak.weak.mp (Seq.pair d.second.weak.weak.weak
          w.first)).mp w.second.second.first
        have z : Seq (q::p::here (lookup 47 a)::Δ) a := changeSeq ha w.second.second.second
        exact Seq.witness 45 (Seq.witness 46 (Seq.pair x (Seq.pair y z)))
      · have f : Fresh 46 Δ := clearSlots (by decide +kernel)
        exact (f.cons (by simp [here,lookup,Fixed.Rel,ex,occurs])).cons
          (by simp [p,here,conj,Fixed.Rel,ex,occurs])
      · simp [lookup,ex,occurs]
    · have f : Fresh 45 Δ := clearSlots (by decide +kernel)
      exact f.cons (by simp [here,lookup,Fixed.Rel,ex,occurs])
    · simp [lookup,ex,occurs]
  exact (Seq.pair l.intro r.intro).intro

end LTF.UG1.Absolute.Truth
