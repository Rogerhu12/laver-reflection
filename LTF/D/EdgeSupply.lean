import LTF.D.FromEdges

/-! A sufficient statement using actual source columns and edges.
Use the former H and H-1 slots for the mark columns. Their original
contents are now computed uniformly from the length parameter. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (Fields hide raise column orbit edge radix chain usable tableOK)
open LTF.D.Internal.Path (height penultimate heightBounds)

def fixed : Fields 22 :=
  { compact with
    predH := penultimate (var 21)
    w := { compact.w with H := height (var 21) } }

def markL : Term 22 := var 17
def markR : Term 22 := var 20

def trajectory (f : Fields 22) : Form 22 :=
  let w := f.w
  let len := Laver.Arith.next f.count
  let endpoints := Form.and (readF w.s f.B f.predH w.prev)
    (.and (readF w.s f.B w.H w.base) (readF (radix w.s w.H) f.X (num 0) w.T))
  .and (tableOK w.s w.M) (.and endpoints
    (.and (column w.H w.s f.B) (.and (orbit w.H w.s w.M f.B)
      (.and (usable len w.H w.s w.M f.B f.X) (chain len w.H w.s w.M w.P f.X)))))

def sourceColumns : Form 22 :=
  let w := fixed.w
  .and (sourceBand w markL w.left) (.and (sourceBand w markR w.right)
    (.and (edge w.H w.s w.M fixed.B markL) (.and (edge w.H w.s w.M w.left.U markR)
      (.and (readF w.s w.T (num 0) w.t) (fullJump w markL markR)))))

def physical : Form 22 := .and (trajectory fixed) sourceColumns

def setHeight : Laver.Arith.Sub 22 22 := fun i =>
  if i.val = 17 then height (var 21) else if i.val = 20 then penultimate (var 21) else var i

theorem recoverConfiguration : Proof [physical] (configuration fixed markL markR) := by
  have h := Proof.here physical []
  have b := heightBounds (Γ := [physical]) (var 21)
  exact .pair (.pair b h.fst) h.snd

theorem recoverFacts : Proof [physical] (compact.facts.sub setHeight) :=
  recoverConfiguration.fst

theorem recoverInitial : Proof [physical] ((initial compact.w).sub setHeight) :=
  fromEdges fixed markL markR recoverConfiguration

theorem recoverBoth : Proof [physical] (requirements.sub setHeight) :=
  .pair recoverFacts recoverInitial

theorem keepsLength : Supply.drop 1 21 setHeight = raise 1 21 := by
  funext i
  have h : i = 0 := Fin.ext (by omega)
  subst i
  rfl

def physicalAtLength : Form 1 := hide 1 21 physical

theorem edgeData : Proof [] (.imp physicalAtLength reducedAtLength) := by
  apply Supply.eliminate 1 21 physical reducedAtLength
  apply Proof.intro
  have k := Supply.introduce 1 21 requirements setHeight recoverBoth
  rw [keepsLength] at k
  exact k

def edgeSentence : Form 0 := .imp ltSentence (.all physicalAtLength)

theorem reduceEdges : PA (.imp edgeSentence reduced) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  have h := ((Proof.here edgeSentence []).more ltSentence).mp (.here _ _)
  exact edgeData.closed.mp h.fresh

theorem edgeTrial : PA (.imp edgeSentence Supply.supply) := reduceEdges.chain toTrial
theorem edgeWindow : PA (.imp edgeSentence Supply.supply3) := reduceEdges.chain toWindow
theorem edgeTriple : PA (.imp edgeSentence Supply.supply5) := reduceEdges.chain toTriple

end LTF.D.Internal.Coordinates
