import LTF.D.MapEdge
import LTF.D.MapColumn
import LTF.D.ChainEdge

/-! Closed PA proofs for the exact column and edge formulas used by
the coordinate checker. All heights, rows and column codes are bound
in the arithmetic formulas. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (column edge tableOK)
open LTF.D.Internal.Coordinates (transport)
variable {n : Nat}

theorem closeLevels {p : Form n} (h : Proof [allLevels n] p) :
    PA (.imp ltSentence (close p)) := by
  induction n with
  | zero =>
    have t : Proof [] (.imp (allLevels 0) p) := .intro h
    exact .intro ((t.more ltSentence).mp ((levelsProof.more ltSentence).mp (.here _ _)))
  | succ n ih =>
    rw [close]
    have t : Proof [] (.imp (allLevels (n+1)) p) := .intro h
    have u := raiseLevels (Proof.here (allLevels n) [])
    exact ih (.gen (t.closed.mp u))

def mapInput (H s M a U V X Y : Term n) : Form n :=
  .and (tableOK s M) (.and (.lt a (two s))
    (.and (column H s U) (.and (column H s V) (.and (edge H s M U V)
      (.and (transport H s M a U X) (transport H s M a V Y))))))

def mapped (H s M X Y : Term n) : Form n :=
  .and (column H s X) (.and (column H s Y) (edge H s M X Y))

def mapRule (H s M a U V X Y : Term n) : Form n :=
  .imp (mapInput H s M a U V X Y) (mapped H s M X Y)

theorem mapRuleOpen (H s M a U V X Y : Term n) :
    Proof [allLevels n] (mapRule H s M a U V X Y) := by
  let p := mapInput H s M a U V X Y
  have j := Proof.here p [allLevels n]
  have l := (Proof.here (allLevels n) []).more p
  have t := j.snd.snd.snd.snd
  have v := mapColumn l j.fst j.snd.fst j.snd.snd.fst t.snd.fst
  have w := mapColumn l j.fst j.snd.fst j.snd.snd.snd.fst t.snd.snd
  exact .intro (.pair v (.pair w (mapEdge l j.fst j.snd.fst t.fst t.snd.fst t.snd.snd)))

def mapSentence : Form 0 := .imp ltSentence (close
  (mapRule (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 8))

theorem mapProof : PA mapSentence :=
  closeLevels (n := 8) (mapRuleOpen (var 7) (var 6) (var 5) (var 4)
    (var 3) (var 2) (var 1) (var 0))

def transInput (H s M U V W : Term n) : Form n :=
  .and (tableOK s M) (.and (column H s U) (.and (column H s V)
    (.and (column H s W) (.and (edge H s M U V) (edge H s M V W)))))

def transRule (H s M U V W : Term n) : Form n :=
  .imp (transInput H s M U V W) (edge H s M U W)

theorem transRuleOpen (H s M U V W : Term n) :
    Proof [allLevels n] (transRule H s M U V W) := by
  let p := transInput H s M U V W
  have l := (Proof.here (allLevels n) []).more p
  have h := Proof.here p [allLevels n]
  have t := h.snd.snd.snd
  exact .intro (chainEdge l h.fst h.snd.fst h.snd.snd.fst t.fst t.snd.fst t.snd.snd)

def transSentence : Form 0 := .imp ltSentence (close
  (transRule (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 6))

theorem transProof : PA transSentence :=
  closeLevels (n := 6) (transRuleOpen (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
