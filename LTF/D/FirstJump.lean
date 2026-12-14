import LTF.D.JumpGuard

/-! Produce a separated target and the row carrying the base to it.
The same row acts as a constant translation above the base top. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Coordinates (withWitness shiftColumn)
open LTF.D.Internal.Supply (tableOK column orbit edge)

variable {n : Nat} {Γ : Context n} {K H s M B V : Term n}

theorem columnSub {m : Nat} (H s B : Term n) (σ : Laver.Arith.Sub n m) :
    (column H s B).sub σ = column (H.sub σ) (s.sub σ) (B.sub σ) := by
  rw [Coordinates.columnEq, Coordinates.columnEq]
  simp only [below, Form.sub, Coordinates.pairSub, upTerm, Term.sub] <;> rfl

def launch (K H s M B V : Term n) : Form n :=
  .and (sampled H s B V) (.and (column H s V)
    (.and (edge H s M B V) (jumpAt K H s M B V H)))

theorem JumpData.target (d : JumpData Γ K H s M B V) :
    Proof Γ (column H s V) := by
  let p := jumpRow K.lift H.lift s.lift M.lift B.lift V.lift H.lift (var 0)
  apply Proof.exE (p := p) (d.reach (selfNext H))
  have e := d.up.more p
  have k := Proof.here p (raiseCtx Γ)
  have u := columnPrefix e.col (ltTrans (roomBase e.bound) (selfNext K.lift))
  have h := mapColumn e.levels e.table k.fst u k.snd.snd
  simp only [Form.lift, columnSub, shiftEq]
  exact h

theorem JumpData.launch (d : JumpData Γ K H s M B V) :
    Proof Γ (Exact.launch K H s M B V) :=
  .pair d.sample (.pair d.target (.pair d.edge (d.reach (selfNext H))))

def jumpInput (K H s M B : Term n) : Form n :=
  .and (tableOK s M) (.and (column K s B) (.and (orbit K s M B) (room K H)))

def jumpOutput (K H s M B : Term n) : Form n :=
  .ex (launch K.lift H.lift s.lift M.lift B.lift (var 0))

theorem firstJump (levels : Proof Γ (allLevels n)) (h : Proof Γ (jumpInput K H s M B)) :
    Proof Γ (jumpOutput K H s M B) := by
  let p := sampled H.lift s.lift B.lift (var 0)
  have d : JumpData (p :: raiseCtx Γ) K.lift H.lift s.lift M.lift B.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK h.fst).more p,
      (shiftColumn h.snd.fst).more p, (raiseRun h.snd.snd.fst).more p,
      (raiseRoom h.snd.snd.snd).more p, Proof.here p _⟩
  exact withWitness (p := p) (sampleOrbit h.fst h.snd.fst h.snd.snd.snd) d.launch

def jumpRule (K H s M B : Term n) : Form n :=
  .imp (jumpInput K H s M B) (jumpOutput K H s M B)

theorem jumpOpen (K H s M B : Term n) : Proof [allLevels n] (jumpRule K H s M B) := by
  let p := jumpInput K H s M B
  exact .intro (firstJump ((Proof.here (allLevels n) []).more p) (Proof.here p _))

def jumpSentence : Form 0 := .imp ltSentence (close
  (jumpRule (var 4) (var 3) (var 2) (var 1) (var 0) : Form 5))

theorem jumpProof : PA jumpSentence :=
  closeLevels (n := 5) (jumpOpen (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
