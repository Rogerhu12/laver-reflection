import LTF.D.ZeroTest

/-! For row one at input x, exact strict motion reduces to the single
entry in column 2^x of a table of modulus 2^(x+1). Equality of levels
is allowed. The small table is an explicit premise of the local rule. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Projection (ground link environment oneLink powerLt zeroTest)
open LTF.D.Internal.Step (C sameResidue)

variable {n : Nat} {Γ : Context n} {s M N x : Term n}

def midpoint (x N : Term n) : Form n :=
  C (two (Laver.Arith.next x)) N (num 1) (two x) (num 0)

theorem atLevels (h : Proof Γ (.lt x s)) (f : Proof Γ (tableOK s M))
    (l : Proof Γ (tableOK (Laver.Arith.next x) N)) :
    Proof Γ (ground (environment (Laver.Arith.next x) s N M)) := by
  have d : Proof Γ (dividesF (two s) (two s)) :=
    divIntro (num 1) (sym (mulOneRight _))
  have e := lowerPower d (noReverseSucc h)
  exact .pair l.snd.snd.snd (.pair f.snd.snd.snd
    (.pair l.snd.fst (.pair f.snd.fst e)))

theorem atPower (h : Proof Γ (.lt x s)) (M N : Term n) :
    Proof Γ (link (environment (Laver.Arith.next x) s N M) ⟨two x,two x⟩) :=
  .pair (powerLt (selfNext x)) (.pair (powerLt h) (sameResidue _ _))

theorem midpointIff (h : Proof Γ (.lt x s)) (f : Proof Γ (tableOK s M))
    (l : Proof Γ (tableOK (Laver.Arith.next x) N)) :
    Proof Γ (.iff (midpoint x N) (divisible s M (num 1) x)) := by
  have g := atLevels h f l
  exact zeroTest g (oneLink g) (atPower h M N)

theorem criterion (h : Proof Γ (.lt x s)) (f : Proof Γ (tableOK s M))
    (l : Proof Γ (tableOK (Laver.Arith.next x) N)) :
    Proof Γ (.iff (increases s M (num 1) x) (midpoint x N)) := by
  have k := ((motionOpen s M (num 1) x).closed.mp f).mp f.snd.fst
  have u := k.mp h
  have b := midpointIff h f l
  exact .pair (u.fst.chain b.snd) (b.fst.chain u.snd)

def halfRule (s M x N : Term n) : Form n :=
  .imp (.lt x s) (.imp (tableOK s M) (.imp (tableOK (Laver.Arith.next x) N)
    (.iff (increases s M (num 1) x) (midpoint x N))))

theorem halfOpen (s M x N : Term n) : Proof [] (halfRule s M x N) := by
  let p := Form.lt x s
  let f := tableOK s M
  let l := tableOK (Laver.Arith.next x) N
  exact .intro (.intro (.intro (criterion (((Proof.here p []).more f).more l)
    ((Proof.here f [p]).more l) (Proof.here l [f,p]))))

def halfSentence : Form 0 :=
  close (halfRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem halfProof : PA halfSentence :=
  closeProof (n := 4) (halfOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
