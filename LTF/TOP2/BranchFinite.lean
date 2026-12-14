import LTF.TOP2.BranchCompiler
import LTF.TOP2.BranchRanks

/-!
# Arithmetic checks at one internal cutoff

The two entries of a forbidden cycle need only be inspected when
both are in range. This also forbids a loop, including at names
for which no equality with a distinguished parameter has been read.
The rank formulas by themselves would not justify that restriction.

The checks do not assert the existence of a certificate. In particular
a supply for the stage construction also has to pay for the row
operations, the specific separation tests and the forward action.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M]

def AcyclicPair (k : M) (u : M → Prop) :=
  ∀ x y, lt (atom 1 x y) k → lt (atom 1 y x) k → u (atom 1 x y) → ¬ u (atom 1 y x)

theorem Atoms.asymm [IsPA M] {α : Type} {π : M → α} {r : α → α → Prop}
    {v : M → Prop} (A : Atoms v π r) (T : Traced v AcyclicPair)
    {x y : α} (h : r x y) : ¬ r y x := by
  obtain ⟨a,rfl⟩ := A.onto x
  obtain ⟨b,rfl⟩ := A.onto y
  obtain ⟨_,_,test,ha,hb,g,f⟩ := T.two (atom 1 a b) (atom 1 b a)
  exact fun j => test a b ha hb (g.mp ((A.mem a b).mpr h)) (f.mp ((A.mem b a).mpr j))

namespace Compile
open LTF.B (Fm)
open LTF.B.EmbeddingFormula (rankStage aboveOmega limit mapsTo)
open LTF.H6.Names.Code (digit sat_digit)
variable {n : Nat}

private def send (k u a b : Term n) : Form n :=
  .imp (.lt a k) (.imp (.lt b k) (.imp (digit u a) (digit u b)))

private def compose (a b c : Term 13) : Form 10 :=
  let k : Term 13 := .var 3
  let u : Term 13 := .var 4
  .all (.all (.all (.imp (.lt a k) (.imp (.lt b k) (.imp (.lt c k)
    (.imp (digit u a) (.imp (digit u b) (digit u c))))))))

def eqF : Form 10 :=
  let x : Term 13 := .var 2
  let y : Term 13 := .var 1
  let z : Term 13 := .var 0
  let e := entry 0 x y
  let d : Term 11 := entry 0 (.var 0) (.var 0)
  .and (.all (.imp (.lt d (.var 1)) (digit (.var 2) d)))
    (.and (.all (.all (send (.var 2) (.var 3) (entry 0 (.var 1) (.var 0))
      (entry 0 (.var 0) (.var 1)))))
      (.and (compose e (entry 0 y z) (entry 0 x z))
        (.and (compose e (entry 1 x z) (entry 1 y z))
          (compose e (entry 1 z x) (entry 1 z y)))))

theorem atEq (σ : Fin 10 → M) :
    sat σ eqF ↔ Equalities (σ 0) (bit (σ 1)) := by
  simp only [eqF,compose,send,sat_and,sat,sat_digit,atEntry]
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩
  · exact fun h => ⟨h.refl,h.symm,h.trans,h.left,h.right⟩

def asymmF : Form 10 :=
  let a : Term 12 := entry 1 (.var 1) (.var 0)
  let b : Term 12 := entry 1 (.var 0) (.var 1)
  .all (.all (.imp (.lt a (.var 2)) (.imp (.lt b (.var 2))
    (.imp (digit (.var 3) a) (.neg (digit (.var 3) b))))))

theorem atAsymm (σ : Fin 10 → M) :
    sat σ asymmF ↔ AcyclicPair (σ 0) (bit (σ 1)) := by
  simp only [asymmF,sat,sat_digit,atEntry,AcyclicPair]
  <;> rfl

def positiveF (θ : Nat → Term 8) (p : Fm) : Form 10 :=
  let a := pos p (fun i => (θ i).lift.lift)
  .and (signedF p) (.imp (.lt a (.var 0)) (digit (.var 1) a))

def eval (θ : Nat → Term 8) (ρ : Fin 8 → M) := fun i => val ρ (θ i)

theorem atPositive (θ : Nat → Term 8) (p : Fm) (ρ : Fin 8 → M) (k u : M) :
    check (positiveF θ p) ρ k u ↔ Positive (eval θ ρ) p k (bit u) := by
  simp only [check,positiveF,sat_and,atSigned,sat,sat_digit,atPos,val_lift,Positive,eval]
  <;> rfl

def ranksF (θ : Nat → Term 8) : Form 10 :=
  let yes := positiveF θ
  .and eqF
    (.and (yes (limit (m := 6) 1).body)
      (.and (yes (limit (m := 6) 2).body)
        (.and (yes (aboveOmega (m := 6) 1).body)
          (.and (yes (.mem 1 2))
            (.and (yes (rankStage (m := 6) 1 3).body)
              (.and (yes (rankStage (m := 6) 2 4).body)
                (.and (yes (.mem 3 4)) (yes (mapsTo (m := 6) 5 3 4).body))))))))

theorem checkAnd (p q : Form 10) (ρ : Fin 8 → M) (k u : M) :
    check (.and p q) ρ k u ↔ check p ρ k u ∧ check q ρ k u :=
  sat_and ..

theorem atRanks (θ : Nat → Term 8) (ρ : Fin 8 → M) (k u : M) :
    check (ranksF θ) ρ k u ↔ Ranks (eval θ ρ) k (bit u) := by
  have eqs : check eqF ρ k u ↔ Equalities k (bit u) := atEq (ext k (ext u ρ))
  simp only [ranksF,checkAnd,eqs,atPositive]
  constructor
  · exact fun ⟨a,b,c,d,e,f,g,h,j⟩ => ⟨a,b,c,d,e,f,g,h,j⟩
  · exact fun t => ⟨t.equality,t.left,t.right,t.beyond,t.order,t.source,t.target,t.inside,t.maps⟩

#print axioms atEq
#print axioms atAsymm
#print axioms atPositive
#print axioms atRanks
end Compile

#print axioms Atoms.asymm
end LTF.TOP2.Branch
