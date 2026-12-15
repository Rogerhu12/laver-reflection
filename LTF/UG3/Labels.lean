import LTF.UG3.OmegaTests
import LTF.UG3.NumberCodes

/-! Absolute tests for the five tags in the actual syntax. At each
    predecessor step the only potentially visible predecessor is
    itself a natural number. -/
namespace LTF.UG3.Labels
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open CodeClosure (fresh natAt)
open SyntaxTags (label)
open Natural (hypotheses)
open Relativize (rel Same)
open Inward (ambient)
set_option maxRecDepth 8192

def law (k : Nat) := imp (mem 15 200) (iff (label k) (rel 200 (label k)))
private def bottom : Rule hypotheses (law 0) := by
  have h : Seq [hypotheses] hypotheses := Seq.top
  have t : Seq [hypotheses] (imp (ambient 200) (law 0)) :=
    (Seq.mp.liftTree (.generalize 4 Natural.empty)).inst 15 (by decide)
  exact (t.mp h.first).intro.proof

private def succTest : Rule (ambient 200) (imp (mem 60 200) (imp (mem 15 200)
    (iff (succAt 60 15) (rel 200 (succAt 60 15))))) := by
  have h : Seq [] (imp (ambient 200) (imp (mem 60 200) (imp (mem 15 200)
      (iff (succAt 60 15) (rel 200 (succAt 60 15)))))) :=
    ((Seq.mp.liftTree (.generalize 4 (.generalize 5 Natural.successor))).inst 60
      (by decide)).inst 15 (by decide)
  exact h.proof

private def predTag (k : Nat) := (label k).change 15 60
private def plus (k : Nat) := neg (all 60 (imp (predTag k) (neg (succAt 60 15))))
private def result (k : Nat) := imp (mem 60 200) (iff (predTag k) (rel 200 (predTag k)))
private def atPredecessor (k : Nat) := imp (mem 15 200) (iff (plus k) (rel 200 (plus k)))

private structure Safe (k : Nat) : Prop where
  changeOK : (law k).allowed 15 60 = true
  natOK : (label k).allowed 15 60 = true
  same : (law k).change 15 60 = result k
  finish : Alpha.check 64 (atPredecessor k) (law (k+1)) = true

private def advance (k : Nat) (d : Rule hypotheses (law k)) (n : Rule (label k) (natAt 15))
    (ok : Safe k) : Rule hypotheses (law (k+1)) := by
  let Γ := [mem 15 200,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak
  have u : Seq Γ (imp (predTag k) (natAt 60)) :=
    (Seq.mp.liftTree (.generalize 15 n)).inst 60
      (Bool.and_eq_true_iff.mpr ⟨ok.natOK,by decide⟩)
  have m : Seq Γ (imp (natAt 60) (mem 60 200)) := h.second.inst 60 (by decide)
  have p : Seq Γ (imp (predTag k) (mem 60 200)) :=
    Seq.intro (m.weak.mp (u.weak.mp Seq.top))
  have t := (Seq.gen 15 ((Seq.mp.liftTree d).mp (Seq.top : Seq [hypotheses] hypotheses))
    (fresh (by decide))).weak (q := mem 15 200)
  have a : Seq Γ (result k) := ok.same ▸ t.inst 60 ok.changeOK
  have b : Same (mem 60 200::Γ) 200 (predTag k) := a.weak.mp Seq.top
  have s : Same (mem 60 200::Γ) 200 (succAt 60 15) :=
    (((Seq.mp.liftTree succTest).mp h.first.weak).mp Seq.top).mp Seq.top.weak
  have f : Same Γ 200 (plus k) :=
    Relativize.deny (Relativize.underAll b (Relativize.deny s.weak) p (fresh (by decide)))
  exact ((Seq.mp.liftTree (Alpha.sound 64 _ _ ok.finish)).mp f.intro).intro.proof

def zero := bottom
def one := advance 0 zero CodeClosure.n0 (by constructor <;> decide +kernel)
def two := advance 1 one CodeClosure.n1 (by constructor <;> decide +kernel)
def three := advance 2 two CodeClosure.n2 (by constructor <;> decide +kernel)
def four := advance 3 three CodeClosure.n3 (by constructor <;> decide +kernel)

end LTF.UG3.Labels
