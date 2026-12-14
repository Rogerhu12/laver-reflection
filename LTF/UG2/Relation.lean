import LTF.U1.Geometry
import LTF.C.PairEnvelope
import LTF.C.SlotPair

/-! A bounded binary relation in the language of the original ZF checker.
The converse of the graph law uses injectivity, so there are no spurious
arguments or values, including outside the proposed bounds. -/
namespace LTF.UG2.Relation
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge)
open Ordered (op)
open EntryCanon (query)
open PairEnvelope (cover)

set_option maxRecDepth 4096

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def power (x y : Nat) := all 55 (iff (mem 55 y) (RankRule.sub 55 x))
def powerSet : Tree (all 60 (ex 61 (power 60 61))) := by
  have h : Seq [] (ex 61 (power 60 61)) := Alpha.convert
    ((Seq.ax .power).inst 60 (by decide +kernel)) (by decide +kernel)
  exact Tree.generalize 60 h.proof

def superset : Tree (all 60 (ex 61 (cover 60 61))) := by
  have d : Seq [power 60 61] (power 60 61) := Seq.top
  have k := Seq.gen 55 d.spec.second (fresh (by decide +kernel))
  exact Tree.generalize 60 ((Stage.liftEx 61 k.intro.proof).mp powerSet.specSelf)

def caps := conj (cover 60 61) (cover 61 62)
private def supply : Tree (ex 61 (ex 62 caps)) := by
  have n : Seq [] (all 60 (ex 61 (cover 60 61))) := ⟨superset⟩
  have m : Seq [] (all 60 (ex 62 (cover 60 62))) := Alpha.convert n (by decide +kernel)
  have e : Seq [] (ex 62 (cover 61 62)) := m.inst 61 (by decide +kernel)
  have d : Seq [] (ex 61 (ex 62 caps)) := by
    apply Seq.obtainEx n.spec _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx e.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 61 (Seq.witness 62 (Seq.pair Seq.top.weak Seq.top))
  exact d.proof

def canon : Tree (iff (query 23 110 112) (edge 23 110 112)) := by
  have d : Seq [] (all 20 (all 21 (all 22
      (iff (query 20 21 22) (edge 20 21 22))))) :=
    ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩
  exact (((d.inst 23 (by decide +kernel)).inst 110 (by decide +kernel)).inst 112 (by decide +kernel)).proof

private def matching : Tree (imp (op 16 114 115) (imp (op 16 110 112)
    (conj (eq 114 110) (eq 115 112)))) := by
  have d : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
      (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32
      (.generalize 33 (.generalize 34 Ordered.inject))))⟩
  exact (((((d.inst 16 (by decide +kernel)).inst 114 (by decide +kernel)).inst 115
    (by decide +kernel)).inst 110 (by decide +kernel)).inst 112 (by decide +kernel)).proof

private def pair : Tree (ex 16 (op 16 110 112)) := by
  have d : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
    ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩
  have h : Seq [] (ex 16 (op 16 110 112)) :=
    Alpha.convert ((d.inst 110 (by decide +kernel)).inst 112 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def inside : Tree (imp caps (imp (conj (mem 110 60) (mem 112 60))
    (imp (op 16 110 112) (mem 16 62)))) := by
  have d : Seq [] (all 34 (all 37 (all 38 (imp caps
      (imp (conj (mem 37 60) (mem 38 60)) (imp (op 34 37 38) (mem 34 62))))))) :=
    ⟨.generalize 34 (.generalize 37 (.generalize 38 PairEnvelope.boundPair))⟩
  exact (((d.inst 16 (by decide +kernel)).inst 110 (by decide +kernel)).inst 112 (by decide +kernel)).proof

variable (p : Nat → Nat → Formula)

def bounded := all 110 (all 112 (imp (p 110 112) (conj (mem 110 60) (mem 112 60))))
def body (t x y : Nat) := conj (op t x y) (p x y)
def matrix (t : Nat) := ex 114 (ex 115 (body p t 114 115))
def separated := all 16 (iff (mem 16 23) (conj (mem 16 62) (matrix p 16)))
def exactGraph := all 110 (all 112 (iff (edge 23 110 112) (p 110 112)))
def supported := all 16 (imp (mem 16 23) (matrix p 16))
def graph := conj (exactGraph p) (supported p)

private def ctx := [separated p,caps,bounded p]

/-- Finite checks on names in the matrix. The proofs contain no set-theoretic
premise. The two moves also certify that the requested family really is
obtained by substitution in a single predicate. -/
structure Slots : Prop where
  moveX : (p 114 115).allowed 114 110 = true
  moveY : (p 110 115).allowed 115 112 = true
  atX : (p 114 115).change 114 110 = p 110 115
  atY : (p 110 115).change 115 112 = p 110 112
  negX : (neg (ex 115 (body p 16 114 115))).allowed 114 110 = true
  negY : (neg (body p 16 110 115)).allowed 115 112 = true
  stepX : (neg (ex 115 (body p 16 114 115))).change 114 110 = neg (ex 115 (body p 16 110 115))
  stepY : (neg (body p 16 110 115)).change 115 112 = neg (body p 16 110 112)
  localFree : [114,115].all (fun n => [p 110 112,op 16 110 112].all
    (fun t => !t.occurs n)) = true
  noPair : (p 110 112).occurs 16 = false
  clear16 : (ctx p).all (fun t => !t.occurs 16) = true
  clearX : (ctx p).all (fun t => !t.occurs 110) = true
  clearY : (ctx p).all (fun t => !t.occurs 112) = true
  clear23 : [caps,bounded p].all (fun t => !t.occurs 23) = true
  clearCaps : [61,62].all (fun n => [ex 23 (graph p),bounded p].all
    (fun t => !t.occurs n)) = true

variable {p}

private def decode (s : Slots p) : Rule (op 16 110 112) (imp (matrix p 16) (p 110 112)) := by
  let Γ := [body p 16 114 115,op 16 110 112]
  have h : Seq Γ (body p 16 114 115) := Seq.top
  have e := ((Seq.mp.liftTree matching).mp h.first).mp Seq.top.weak
  have a : Seq Γ (p 110 115) := s.atX ▸ eqMove e.first h.second s.moveX
  have b : Seq Γ (p 110 112) := s.atY ▸ eqMove e.second a s.moveY
  exact (Height.unpack [114,115] b s.localFree).intro.intro.proof

private def encode (s : Slots p) : Rule (body p 16 110 112) (matrix p 16) := by
  let n := all 114 (neg (ex 115 (body p 16 114 115)))
  have d : Seq [n,body p 16 110 112] n := Seq.top
  have u : Seq [n,body p 16 110 112] (neg (ex 115 (body p 16 110 115))) :=
    s.stepX ▸ d.inst 110 s.negX
  have a : Seq [n,body p 16 110 112] (neg (body p 16 110 112)) :=
    s.stepY ▸ (Seq.dne u).inst 112 s.negY
  exact (Seq.deny Seq.top.weak a).intro.proof

private def readAt (s : Slots p) : Seq (ctx p) (iff (edge 23 110 112) (p 110 112)) := by
  have d : Seq (ctx p) (separated p) := Seq.top
  have c : Seq (ctx p) caps := Seq.top.weak
  have b : Seq (ctx p) (bounded p) := Seq.top.weak.weak
  have a : Seq (ctx p) (iff (query 23 110 112) (edge 23 110 112)) := Seq.mp.liftTree canon
  apply Seq.pair
  · apply Seq.intro
    apply Seq.obtainEx (a.second.weak.mp Seq.top) _ ((fresh s.clear16).cons (by decide +kernel)) s.noPair
    let Γ := conj (mem 16 23) (op 16 110 112)::edge 23 110 112::ctx p
    have w : Seq Γ (conj (mem 16 23) (op 16 110 112)) := Seq.top
    exact ((Seq.mp.liftTree (decode s)).mp w.second).mp
      (d.spec.first.weak.weak.mp w.first).second
  · apply Seq.intro
    apply a.first.weak.mp
    apply Seq.obtainEx (Seq.mp.liftTree pair) _ ((fresh s.clear16).cons s.noPair) (by decide +kernel)
    let Γ := op 16 110 112::p 110 112::ctx p
    have w : Seq Γ (op 16 110 112) := Seq.top
    have z := (((Seq.mp.liftTree inside).mp c.weak.weak).mp
      (b.spec.spec.weak.weak.mp Seq.top.weak)).mp w
    have m := (Seq.mp.liftTree (encode s)).mp (Seq.pair w Seq.top.weak)
    exact Seq.witness 16 (Seq.pair (d.spec.second.weak.weak.mp (Seq.pair z m)) w)

/-- Separation from a double power set, followed by decoding at arbitrary
arguments. The support part retains the pair object itself. -/
def make (s : Slots p) (sep : Tree (ex 23 (separated p))) :
    Rule (bounded p) (ex 23 (graph p)) := by
  have d : Seq (ctx p) (separated p) := Seq.top
  have a := Seq.gen 110 (Seq.gen 112 (readAt s) (fresh s.clearY)) (fresh s.clearX)
  have b : Seq (ctx p) (supported p) :=
    Seq.gen 16 (Seq.intro (d.spec.first.weak.mp Seq.top).second) (fresh s.clear16)
  have k : Seq [caps,bounded p] (ex 23 (graph p)) :=
    Seq.obtainEx (Seq.mp.liftTree sep) (Seq.witness 23 (Seq.pair a b)) (fresh s.clear23)
      (by simp [ex, occurs])
  have m := Height.unpack [61,62] k s.clearCaps
  exact (m.intro.mp (Seq.mp.liftTree supply)).intro.proof

def boundedGraph (s : Slots p) (sep : Tree (ex 23 (separated p))) :
    Rule (conj caps (bounded p)) (ex 23 (conj (RankRule.sub 23 62) (exactGraph p))) := by
  have d : Seq (ctx p) (separated p) := Seq.top
  have a := Seq.gen 110 (Seq.gen 112 (readAt s) (fresh s.clearY)) (fresh s.clearX)
  have b : Seq (ctx p) (RankRule.sub 23 62) :=
    Seq.gen 16 (Seq.intro (d.spec.first.weak.mp Seq.top).first) (fresh s.clear16)
  have k : Seq [caps,bounded p] (ex 23 (conj (RankRule.sub 23 62) (exactGraph p))) :=
    Seq.obtainEx (Seq.mp.liftTree sep) (Seq.witness 23 (Seq.pair b a)) (fresh s.clear23)
      (by simp [ex, occurs])
  have h : Seq [conj caps (bounded p)] (conj caps (bounded p)) := Seq.top
  exact (((Seq.mp.liftTree k.intro.intro.proof).mp h.second).mp h.first).intro.proof

def exactOnly (s : Slots p) (sep : Tree (ex 23 (separated p))) :
    Rule (bounded p) (ex 23 (exactGraph p)) :=
  cut (make s sep) (Stage.liftEx 23 project)

end LTF.UG2.Relation
