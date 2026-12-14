import LTF.UG2.Relation
import LTF.C.FastAlpha
import LTF.UG2.Assignment
import LTF.UG2.TupleAtom

/-! Project all five formation and truth clauses from the actual
language and the two Tarski graphs in the embedding formula. The
assignment length in slot 6 is still arbitrary. -/
namespace LTF.UG2.CodeLaws
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open AtomicClause (maps bundle)
open EntryCanon (query)
open Ordered (op)
open SyntaxTags (label)
open Relation (fresh)

set_option maxRecDepth 8192

def binary (k x y c : Nat) := ex 14 (conj (op 14 x y) (ex 15 (conj (label k) (op c 15 14))))
def unary (x c : Nat) := ex 15 (conj (label 2) (op c 15 x))
def atomTag (k : Nat) := binary k 251 252 250
def basics := all 251 (all 252 (all 250
  (imp (conj (mem 251 6) (conj (mem 252 6) (imp (neg (atomTag 0)) (atomTag 1))))
    (mem 250 7))))
def atoms (k : Nat) := conj (mem 251 6) (conj (mem 252 6) (atomTag k))
def notGuard := conj (mem 251 7) (unary 251 250)
def impGuard := conj (mem 251 7) (conj (mem 252 7) (atomTag 3))
def allGuard := conj (mem 251 6) (conj (mem 252 7) (atomTag 4))
def formation := conj basics (conj (all 251 (all 250 (imp notGuard (mem 250 7))))
  (conj (all 251 (all 252 (all 250 (imp impGuard (mem 250 7)))))
    (all 251 (all 252 (all 250 (imp allGuard (mem 250 7)))))))

def atomRule (k : Nat) (q : Nat → Nat → Formula) (s r : Nat) :=
  all 251 (all 252 (all 250 (imp (atoms k)
    (iff (query r 250 s) (TupleAtom.atom q s 251 252)))))
def negRule (s r : Nat) := all 251 (all 250 (imp notGuard
  (iff (query r 250 s) (neg (query r 251 s)))))
def impRule (s r : Nat) := all 251 (all 252 (all 250 (imp impGuard
  (iff (query r 250 s) (imp (query r 251 s) (query r 252 s))))))
def matrix (i s t v : Nat) (a : Formula) :=
  all t (imp (conj (maps t 6 v) (Assignment.off i s t)) a)
def allRule (s t v r : Nat) := all 251 (all 252 (all 250 (imp allGuard
  (iff (query r 250 s) (matrix 251 s t v (query r 252 t))))))
def clauses (s t v r : Nat) := all s (imp (maps s 6 v)
  (conj (atomRule 0 eq s r) (conj (atomRule 1 mem s r)
    (conj (negRule s r) (conj (impRule s r) (allRule s t v r))))))
def two (v r : Nat) := conj (clauses 210 211 v r) (clauses 211 210 v r)
def laws := conj formation (conj (two 3 8) (two 4 9))

private def conv {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q h)).mp d

private def grammar : Rule AtomicClause.lang formation := by
  have h : Seq [AtomicClause.lang] AtomicClause.lang := Seq.top
  exact (conv h.first (q := formation) (by decide +kernel)).intro.proof

private def source : Rule AtomicClause.sat₀ (two 3 8) := by
  have h : Seq [AtomicClause.sat₀] AtomicClause.sat₀ := Seq.top
  have a := conv h.second (q := clauses 210 211 3 8) (by decide +kernel)
  have b := conv h.second (q := clauses 211 210 3 8) (by decide +kernel)
  exact (Seq.pair a b).intro.proof

private def target : Rule AtomicClause.sat₁ (two 4 9) := by
  have h : Seq [AtomicClause.sat₁] AtomicClause.sat₁ := Seq.top
  have a := conv h.second (q := clauses 210 211 4 9) (by decide +kernel)
  have b := conv h.second (q := clauses 211 210 4 9) (by decide +kernel)
  exact (Seq.pair a b).intro.proof

def get : Rule bundle laws := by
  have h : Seq [bundle] bundle := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree grammar).mp h.first) (Seq.pair
    ((Seq.mp.liftTree source).mp h.second.first)
    ((Seq.mp.liftTree target).mp h.second.second.first))).intro.proof

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def innerPair : Seq [] (ex 14 (op 14 251 252)) :=
  Alpha.convert ((pairs.inst 251 (by decide +kernel)).inst 252 (by decide +kernel)) (by decide +kernel)
private def outerPair : Seq [] (ex 250 (op 250 15 14)) :=
  Alpha.convert ((pairs.inst 15 (by decide +kernel)).inst 14 (by decide +kernel)) (by decide +kernel)

private theorem outside (k : Nat) : (label k).occurs 250 = false := by
  change (fromB (LTF.B.nm k 15)).occurs 250 = false
  rw [← occurs_toB,roundtrip]
  exact LTF.B.nm_free k 15 250 (by decide +kernel)

def bin (k : Nat) : Tree (ex 250 (atomTag k)) := by
  let Γ := [label k,op 14 251 252]
  have a : Seq Γ (ex 250 (op 250 15 14)) := Seq.mp.liftTree outerPair.proof
  have b : Seq Γ (ex 250 (atomTag k)) := by
    apply Seq.obtainEx a _ (fresh (by simp [Γ,outside,op,Restriction.unordered,ex,iff,conj,occurs]))
      (by simp [ex,occurs])
    exact Seq.witness 250 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  have d := Seq.obtainEx (Seq.mp.liftTree (SyntaxTags.labelExists k)) b (fresh (by decide +kernel))
    (by simp [atomTag,binary,ex,conj,occurs,op,Restriction.unordered,iff])
  exact (Seq.obtainEx innerPair d (fresh (by decide +kernel)) (by
    simp [atomTag,binary,ex,occurs])).proof

def un : Tree (ex 250 (unary 251 250)) := by
  have h : Seq [] (ex 32 (unary 251 32)) :=
    (Seq.mp.liftTree (.generalize 31 SyntaxTags.negExists)).inst 251 (by decide +kernel)
  exact (Alpha.convert h (q := ex 250 (unary 251 250)) (by decide +kernel)).proof

end LTF.UG2.CodeLaws
