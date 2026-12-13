import LTF.D.Row

/-! Specialization of a bounded family of prefix witnesses inside PA. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {n : Nat} {Γ : Context n}

def fixedRow (s M a : Term n) : Form (n+1) :=
  .and (.lt (var 0) (two s.lift)) (fixesF s.lift M.lift (var 0) a.lift)

/-- Variable 0 is q and variable 1 is the last source index r. -/
def payload (s M U T : Term n) : Form (n+2) :=
  prefixF s.lift.lift M.lift.lift (var 0) U.lift.lift T.lift.lift (var 1)

/-- The row is chosen separately under each index binder. -/
def witnessesF (H s M a U T : Term n) : Form n :=
  below H (.ex (.and ((fixedRow s M a).sub (Sub.shift n).up) (payload s M U T)))

def atIndex (s M U T i : Term n) : Form (n+1) :=
  (payload s M U T).sub (Sub.plug i).up

def eligibleF (s M base a U T : Term n) : Form n :=
  .ex (.and (fixedRow s M a)
    (.and (fixesF s.lift M.lift (var 0) (Laver.Arith.next base.lift))
      (atIndex s M U T (num 5))))

theorem takeIndex {H s M a U T i : Term n}
    (h : Proof Γ (witnessesF H s M a U T)) (hi : Proof Γ (.lt i H)) :
    Proof Γ (.ex (.and (fixedRow s M a) (atIndex s M U T i))) := by
  have k := specializeBelow (R := .ex (.and ((fixedRow s M a).sub (Sub.shift n).up)
    (payload s M U T))) h hi
  change Proof Γ (.ex (.and (((fixedRow s M a).sub (Sub.shift n).up).sub (Sub.plug i).up)
    (atIndex s M U T i))) at k
  rw [restoreBody] at k
  exact k

theorem eligibleImp (s M base a U T : Term n) :
    Proof [] (.imp (.lt base a)
      (.imp (.ex (.and (fixedRow s M a) (atIndex s M U T (num 5))))
        (eligibleF s M base a U T))) := by
  let p := Form.and (fixedRow s M a) (atIndex s M U T (num 5))
  let Δ := raiseCtx [Form.ex p, .lt base a]
  apply Proof.intro
  apply Proof.intro
  refine Proof.exE (p := p) (.here _ _) ?_
  have hb : Proof Δ (Form.lt base a).lift := .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Form.lift, Form.sub, shiftEq] at hb
  have k := Proof.here p Δ
  have f : Proof (p :: Δ) (fixesF s.lift M.lift (var 0) a.lift) := k.fst.snd
  have hq : Proof (p :: Δ) (fixesF s.lift M.lift (var 0) (Laver.Arith.next base.lift)) :=
    .mp (.mp (restrictImp base.lift a.lift (fixBody s.lift M.lift (var 0))).closed
      (hb.more p)) f
  unfold eligibleF
  exact repack (.pair k.fst (.pair hq k.snd))

theorem takeSix {H s M base a U T : Term n} (hH : Proof Γ (.lt (num 5) H))
    (hb : Proof Γ (.lt base a)) (h : Proof Γ (witnessesF H s M a U T)) :
    Proof Γ (eligibleF s M base a U T) :=
  .mp (.mp (eligibleImp s M base a U T).closed hb) (takeIndex h hH)

def sixthRule (H s M base a U T : Term n) : Form n :=
  .imp (.lt (num 5) H) (.imp (.lt base a)
    (.imp (witnessesF H s M a U T) (eligibleF s M base a U T)))

theorem sixthDerivation (H s M base a U T : Term n) :
    Proof [] (sixthRule H s M base a U T) := by
  let w := witnessesF H s M a U T
  let b := Form.lt base a
  let h := Form.lt (num 5) H
  exact .intro (.intro (.intro (takeSix (((Proof.here h []).more b).more w)
    ((Proof.here b [h]).more w) (Proof.here w [b,h]))))

/-- Outer to inner: height, table level, table code, base top,
source first digit, source digit block, target digit block. -/
def sixthSentence : Form 0 :=
  close (sixthRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7)

theorem sixthProof : PA sixthSentence :=
  closeProof (n := 7) (sixthDerivation (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal
