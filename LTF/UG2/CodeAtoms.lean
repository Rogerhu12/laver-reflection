import LTF.UG2.Sat
import LTF.UG2.ChangeName

namespace LTF.UG2.CodeAtoms
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open CodeLaws (laws)
open Alphabet (conditions names key)
open CodeRecord (record atom item)
open Sat (cert keyLow)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def base := conj conditions laws

def staticPair (r : Nat → Nat → Formula) :=
  imp laws (imp (conj (mem 251 6) (mem 252 6)) (ex 250 (record 250 (atom r 251 252))))
def typedPair (r : Nat → Nat → Formula) (x y : Nat) :=
  imp laws (imp (conj (mem (key x) 6) (mem (key y) 6))
    (ex 250 (record 250 (atom r (key x) (key y)))))

private theorem pairShift (x y : Nat) (r : Nat → Nat → Formula)
    (hr : r = eq ∨ r = mem) :
    ((staticPair r).change 251 (key x)).change 252 (key y) = typedPair r x y := by
  have f : laws.change 251 (key x) = laws := ChangeName.inert (by decide +kernel)
  have g : laws.change 252 (key y) = laws := ChangeName.inert (by decide +kernel)
  have ne : key x ≠ 252 := by have h := keyLow (i := x); omega
  rcases hr with rfl|rfl <;>
    simp [staticPair,typedPair,record,item,atom,TupleAtom.atom,
      AtomicClause.maps,Coordinate.total,Ordered.op,
      EntryCanon.query,Restriction.unordered,conj,iff,ex,change,ne,f,g] <;> rfl

private def paired (x y : Nat) (r : Nat → Nat → Formula)
    (hr : r = eq ∨ r = mem) (h : Tree (staticPair r)) : Tree (typedPair r x y) := by
  have k : (staticPair r).bound ≤ 300 := by rcases hr with rfl|rfl <;> decide +kernel
  have a : (all 252 (staticPair r)).bound ≤ key x := by
    have v := keyLow (i := x)
    simp only [bound]
    omega
  have w : Seq [] (all 251 (all 252 (staticPair r))) :=
    ⟨.generalize 251 (.generalize 252 h)⟩
  have d : Seq [] (all 252 ((staticPair r).change 251 (key x))) :=
    w.inst (key x) (ChangeName.high a)
  have e := d.inst (key y) (ChangeName.highAfter (Nat.le_trans k keyLow))
  rw [pairShift x y r hr] at e
  exact e.proof

def equal (x y : Nat) (hx : x ∈ names) (hy : y ∈ names) :
    Rule base (ex 250 (cert (eq x y) 250)) := by
  have h : Seq [base] base := Seq.top
  have k := (Seq.mp.liftTree (paired x y eq (.inl rfl) CodeRecord.equal)).mp h.second
  have a := (Seq.mp.liftTree (Alphabet.memKey x hx)).mp h.first
  have b := (Seq.mp.liftTree (Alphabet.memKey y hy)).mp h.first
  exact (k.mp (Seq.pair a b)).intro.proof

def member (x y : Nat) (hx : x ∈ names) (hy : y ∈ names) :
    Rule base (ex 250 (cert (mem x y) 250)) := by
  have h : Seq [base] base := Seq.top
  have k := (Seq.mp.liftTree (paired x y mem (.inr rfl) CodeRecord.member)).mp h.second
  have a := (Seq.mp.liftTree (Alphabet.memKey x hx)).mp h.first
  have b := (Seq.mp.liftTree (Alphabet.memKey y hy)).mp h.first
  exact (k.mp (Seq.pair a b)).intro.proof

def template := imp laws (imp (conj (mem 251 6) (mem 252 7))
  (ex 250 (record 250 (CodeRecord.a 251))))
def binder (x : Nat) := imp laws (imp (conj (mem (key x) 6) (mem 252 7))
  (ex 250 (record 250 (CodeRecord.a (key x)))))
private theorem bindShift (x : Nat) : template.change 251 (key x) = binder x := by
  have f : laws.change 251 (key x) = laws := ChangeName.inert (by decide +kernel)
  simp [template,binder,record,item,CodeRecord.a,CodeLaws.matrix,Assignment.off,
    AtomicClause.maps,Coordinate.total,Ordered.op,
      EntryCanon.query,Restriction.unordered,conj,iff,ex,change,f] <;> rfl

def quantify (x : Nat) : Tree (binder x) := by
  have k : template.bound ≤ 300 := by decide +kernel
  have s : Seq [] (all 251 template) := ⟨.generalize 251 CodeRecord.quantifier⟩
  have e := s.inst (key x) (ChangeName.high (Nat.le_trans k keyLow))
  rw [bindShift x] at e
  exact e.proof

end LTF.UG2.CodeAtoms
