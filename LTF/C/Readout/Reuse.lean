import LTF.C.Readout.Finite
import LTF.C.Readout.Inputs

/-! A single first-return ticket for the finite table and both traversals.
All three usable premises are interderivable in the original calculus. -/
namespace LTF.C.Hilbert.Readout.Reuse
open Formula
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

def facts := conj Bundle.facts (conj RightOrbit.endpoint Finite.statement)

/-- Preserve the old common index and column. In particular the table
in atReturn has the very same predecessor 14 as First.limit. -/
private def half : Rule (ex 65 Finite.marked) (conj First.ticket (ex 65 Half.output)) := by
  have h : Seq [ex 65 Finite.marked] (ex 65 Finite.marked) := Seq.top
  have t : Seq [Finite.marked,ex 65 Finite.marked] Finite.marked := Seq.top
  have u := Seq.pair t.first.first (Seq.witness 65 t.first.second.first)
  exact (Seq.obtainEx h u (by simp [Fresh,ex,occurs]) (by decide)).intro.proof

def project : Rule facts orbit := by
  have h : Seq [facts] facts := Seq.top
  have w : Rule Finite.statement halfTicket := Stage.liftEx 14 (Stage.liftEx 1 half)
  exact (Seq.pair h.first ((Seq.mp.liftTree w).mp h.second.second)).intro.proof

def prepare : Rule Reduction.data facts := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have b := (Seq.mp.liftTree Bundle.openTree).mp h
  have e := (Seq.mp.liftTree RightOrbit.last).mp h
  have t := (Seq.mp.liftTree Finite.derive).mp h
  exact (Seq.pair b (Seq.pair e t)).intro.proof

def expand : Rule orbit facts := by
  have h : Seq [orbit] orbit := Seq.top
  exact ((Seq.mp.liftTree prepare).mp h.first.first).intro.proof

def enriched : Rule Direct.enriched (Stage.bind facts 58) :=
  Stage.liftBind (LTF.U1.cut (LTF.U1.project (q := conj Squares.formula NoCycles.two)) prepare) 58

def finish (d : Tape.Arrow facts goal) : Checked Direct.readout :=
  generalize 0 (Tape.weaken Statement.inductiveAtZero
    (Tape.chain (compile enriched) (Tape.hideStages unary d 58)))

def recover (d : Checked Direct.readout) : Tape.Arrow facts goal :=
  Tape.chain (compile project) (Tape.recover d)

theorem exactCut : Nonempty (Checked Direct.readout) ↔ Nonempty (Tape.Arrow facts goal) :=
  ⟨fun ⟨d⟩ => ⟨recover d⟩, fun ⟨d⟩ => ⟨finish d⟩⟩

def readout (a : Tape.Period) (b : Tape.Digits) : Checked Direct.readout :=
  finish (Tape.chain (compile project) (Tape.join a b))

def upper (s : Checked Direct.prepared) (a : Tape.Period) (b : Tape.Digits) :=
  Direct.withStages s (readout a b)

theorem verified :
    B.Prf .zf (code enriched) (toB (imp Direct.enriched (Stage.bind facts 58))).code = true :=
  checked enriched

#check project
#check enriched
#check readout
#print axioms exactCut
#print axioms verified
#print axioms upper
end LTF.C.Hilbert.Readout.Reuse
