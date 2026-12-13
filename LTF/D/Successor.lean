import LTF.D.Step

/-! Derive the recursion at ordinary and wrapping successors, using the
same cell for the two outputs. Both types of successor use the first column. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n : Nat} {Γ : Context n}

/-- For any predicate, either the ordinary or the wrap branch suffices.
Writing a disjunction by negation and implication keeps the primitive syntax. -/
def succF (d a u : Term n) : Form n :=
  let t := Laver.Arith.next a
  .imp (.neg (.and (.lt t d) (.eq t u))) (.and (.eq t d) (.eq (num 0) u))

theorem byCases (p q r : Form n)
    (h : Proof Γ (.imp (.neg p) q))
    (hp : Proof Γ (.imp p r)) (hq : Proof Γ (.imp q r)) : Proof Γ r := by
  have np : Proof (.neg r :: Γ) (.neg p) :=
    .negI (((hp.more (.neg r)).more p).mp (.here _ _)) ((Proof.here (.neg r) Γ).more p)
  exact .reductio ((hq.more _).mp ((h.more _).mp np)) (.here _ _)

def evidence (d M a : Term n) : Form n :=
  .and (.imp (.lt (Laver.Arith.next a) d) (C d M a (num 1) (Laver.Arith.next a)))
    (.imp (.eq (Laver.Arith.next a) d) (C d M a (num 1) (num 0)))

/-- Independent four-slot version. -/
def firstRule (d M a u : Term n) : Form n :=
  .imp (validF d M).toForm (.imp (.lt a d) (.imp (succF d a u) (C d M a (num 1) u)))

theorem successorEntry :
    Proof [] (firstRule (var 3) (var 2) (var 1) (var 0) : Form 4) := by
  let d : Term 4 := var 3
  let M : Term 4 := var 2
  let a : Term 4 := var 1
  let u : Term 4 := var 0
  let t := Laver.Arith.next a
  let p := Form.and (.lt t d) (.eq t u)
  let q := Form.and (.eq t d) (.eq (num 0) u)
  let H := (validF d M).toForm
  let K := Form.lt a d
  let J := succF d a u
  let Δ := [J,K,H]
  have v := ((Proof.here H []).more K).more J
  have small := (Proof.here K [H]).more J
  have k : Proof Δ (evidence d M a) := (v.snd.fst.spec a).mp small
  have hp := Proof.here p Δ
  have hq := Proof.here q Δ
  have left : Proof (p :: Δ) (C d M a (num 1) u) :=
    Proof.replace (C (var 4) (var 3) (var 2) (num 1) (var 0)) hp.snd
      ((k.fst.more p).mp hp.fst)
  have right : Proof (q :: Δ) (C d M a (num 1) u) :=
    Proof.replace (C (var 4) (var 3) (var 2) (num 1) (var 0)) hq.snd
      ((k.snd.more q).mp hq.fst)
  exact .intro (.intro (.intro (byCases p q _ (.here _ _) (.intro left) (.intro right))))

def aSlots : Laver.Arith.Sub 4 7 := fun i =>
  if i.val = 0 then var 1 else if i.val = 1 then var 4 else if i.val = 2 then var 5 else var 6

def bSlots : Laver.Arith.Sub 4 7 := fun i =>
  if i.val = 0 then var 0 else if i.val = 1 then var 3 else if i.val = 2 then var 5 else var 6

theorem stepA : Proof [] (firstRule (var 6) (var 5) (var 4) (var 1) : Form 7) :=
  Supply.instantiate successorEntry aSlots

theorem stepB : Proof [] (firstRule (var 6) (var 5) (var 3) (var 0) : Form 7) :=
  Supply.instantiate successorEntry bSlots

def computed (d M a b x u v : Term n) : Form n :=
  .and (C d M a b x) (.and (succF d a u) (succF d b v))

def nextFormula (d M a b x u v : Term n) : Form n :=
  .imp (validF d M).toForm (.imp (.and (.lt a d) (.and (.lt b d) (.lt (num 1) d)))
    (.imp (computed d M a b x u v) (commonValue d M a x u v)))

theorem nextDerivation : Proof [] (nextFormula
    (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7) := by
  let p := computed (n := 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)
  let v : Form 7 := (validF (var 6) (var 5)).toForm
  have h := ((Proof.here v []).more bounds7).more p
  have b := (Proof.here bounds7 [v]).more p
  have m := Proof.here p [bounds7,v]
  have a1 := ((stepA.closed.mp h).mp b.fst).mp m.snd.fst
  have b1 := ((stepB.closed.mp h).mp b.snd.fst).mp m.snd.snd
  exact .intro (.intro (.intro (((recursion.closed.mp h).mp b).mp (.pair b1 (.pair m.fst a1)))))

def nextSentence : Form 0 :=
  close (nextFormula (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7)

theorem nextProof : PA nextSentence := closeProof nextDerivation

end LTF.D.Internal.Step
