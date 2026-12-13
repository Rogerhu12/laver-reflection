import LTF.UG2.Arity.RelTransport

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelAgreement.lean. -/
/-! Read the same ambient agreement at one relativized formula. The
witness for the transported tuple is independent of the choice of formula. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- At either level, the distinguished parameter occupies coordinate n.
This relates two readings on one side and says nothing about the embedding. -/
def evaluates (s t d v r u : Nat) := all s (all t
  (imp (conj (Tuple.maps s 100 d) (padded s t d v))
    (iff (query r 106 s) (query u 107 t))))

def codeReads := conj (mem 107 71)
  (conj (evaluates 104 74 30 84 102 72) (evaluates 105 75 91 85 103 73))
def relative := all 106 (imp (mem 106 101) (ex 107 codeReads))
def same (i f r s u t : Nat) := all i (imp (mem i f) (iff (query r i s) (query u i t)))
def ambientSame := same 107 71 72 74 73 75
def localSame := same 106 101 102 104 103 105

def ambientResult := conj (Tuple.maps 75 70 85)
  (conj (transports 86 70 74 75) ambientSame)
def ambientAgreement := all 74 (imp (Tuple.maps 74 70 84) (ex 75 ambientResult))
def localResult := conj (Tuple.maps 105 100 91)
  (conj (transports 53 100 104 105) localSame)
def localAgreement := all 104 (imp inputTuple (ex 105 localResult))
def data := conj control (conj relative ambientAgreement)

private def link {Γ : List Formula} {p q r : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def readings := conj relative (conj ambientSame
  (conj (conj inputTuple (padded 104 74 30 84))
    (conj (Tuple.maps 105 100 91) (padded 105 75 91 85))))

private def readSame : Rule readings localSame := by
  let Γ := [codeReads,mem 106 101,readings]
  have c : Seq Γ codeReads := Seq.top
  have h : Seq Γ readings := Seq.top.weak.weak
  have a := c.second.first.spec.spec.mp h.second.second.first
  have b := c.second.second.spec.spec.mp h.second.second.second
  have u := link a (link (h.second.first.spec.mp c.first) (Seq.pair b.second b.first))
  have d : Seq [readings] readings := Seq.top
  have r : Seq [mem 106 101,readings] (iff (query 102 106 104) (query 103 106 105)) :=
    Seq.obtainEx (d.first.spec.weak.mp Seq.top) u (clearSlots (by decide)) (by decide)
  exact (Seq.gen 106 r.intro (clearSlots (by decide))).intro.proof

private def context := [ambientResult,padded 104 74 30 84,inputTuple,data]

private def matchTarget : Seq context (ex 105 localResult) := by
  have a : Seq context ambientResult := Seq.top
  have p : Seq context (padded 104 74 30 84) := Seq.top.weak
  have s : Seq context inputTuple := Seq.top.weak.weak
  have d : Seq context data := Seq.top.weak.weak.weak
  have k : Seq context parameters := Seq.pair d.first
    (Seq.pair s (Seq.pair p (Seq.pair a.first a.second.first)))
  apply Seq.obtainEx ((Seq.mp.liftTree trimTuple).mp k) _ (clearSlots (by decide)) (by decide)
  let body := conj outputTuple (padded 105 75 91 85)
  have t : Seq (body::context) body := Seq.top
  have b : Seq (body::context) readings := Seq.pair d.second.first.weak
    (Seq.pair a.second.second.weak (Seq.pair (Seq.pair s.weak p.weak)
      (Seq.pair t.first.first t.second)))
  have u := (Seq.mp.liftTree readSame).mp b
  exact Seq.witness 105 (Seq.pair t.first.first (Seq.pair t.first.second u))

def compareTuples : Rule data localAgreement := by
  let Γ := [inputTuple,data]
  have d : Seq Γ data := Seq.top.weak
  have k : Seq Γ extensionData := Seq.pair d.first.first (Seq.pair d.first.second.first Seq.top)
  have z : Seq Γ (ex 105 localResult) := by
    apply Seq.obtainEx ((Seq.mp.liftTree extendTuple).mp k) _ (clearSlots (by decide)) (by decide)
    exact Seq.obtainEx (d.second.second.spec.weak.mp Seq.top.first) matchTarget
      (clearSlots (by decide)) (by decide)
  exact (Seq.gen 104 z.intro (clearSlots (by decide))).intro.proof

end LTF.UG2.Arity
