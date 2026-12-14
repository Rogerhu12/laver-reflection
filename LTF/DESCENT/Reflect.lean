import LTF.DESCENT.Collect
import LTF.DESCENT.Interior

/-! Descend each witness from an adjacent pair to the exact internal
code under inspection. Both applications of elementarity for replacement
use the same two assignments and the same matrix. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.DESCENT.World (unionBody powerBody sliceBody premise imageBody)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

namespace Adjacent
variable (d : Adjacent L U) (cuts : d.Cuts) {z q : M}

include cuts in
theorem union (h : Runs (fixed .union) (pair z q) (num 1)) : L.Valid q := by
  obtain ⟨_,r,s⟩ := runEq (a := B.Raw.A.id)
    (b := .lit (B.cons B.ZAx.union.code B.ZAx.union.form.code)) h
  have eq := (runId r).symm.trans (runLit s)
  rw [numCons] at eq
  rw [(pair_inj eq).2]
  intro e
  obtain ⟨f,rel⟩ := d.element.assignments e
  apply (L.literally unionBody e).mpr
  intro a
  apply (d.element.transfer (wfNumeral unionBody) (rel.put (num 0) a)).mpr
  exact (U.unionAt f (d.inc a)).mpr (d.unionAbove cuts a)

include cuts in
theorem power (h : Runs (fixed .power) (pair z q) (num 1)) : L.Valid q := by
  obtain ⟨_,r,s⟩ := runEq (a := B.Raw.A.id)
    (b := .lit (B.cons B.ZAx.power.code B.ZAx.power.form.code)) h
  have eq := (runId r).symm.trans (runLit s)
  rw [numCons] at eq
  rw [(pair_inj eq).2]
  intro e
  obtain ⟨f,rel⟩ := d.element.assignments e
  apply (L.literally powerBody e).mpr
  intro a
  apply (d.element.transfer (wfNumeral powerBody) (rel.put (num 0) a)).mpr
  exact (U.powerAt f (d.inc a)).mpr (d.powerAbove cuts a)

include cuts in
theorem separation (h : Runs (scheme 7 sepA) (pair z q) (num 1)) : L.Valid q := by
  obtain ⟨p,n,_,w,b,out⟩ := readSep h
  apply L.close out
  intro e
  obtain ⟨f,rel⟩ := d.element.assignments e
  apply (L.separationAt w b e).mpr
  intro a
  apply (L.sliceAt w b e a).mp
  apply (d.element.transfer (wfSlice n w) (rel.put (input n) a)).mpr
  exact (U.sliceAt w b f (d.inc a)).mpr (cuts.high _ (.unary p f w) (d.inc a))

include cuts in
theorem replacement (h : Runs (scheme 8 replA) (pair z q) (num 1)) : L.Valid q := by
  obtain ⟨p,n,_,w,b,out⟩ := readRepl h
  apply L.close out
  intro e
  obtain ⟨f,rel⟩ := d.element.assignments e
  apply (L.replacementAt w b e).mpr
  intro a lo
  have relA := rel.put (input n) a
  have hi := (U.premiseAt w b f (d.inc a)).mp
    ((d.element.transfer (wfPremise n w) relA).mp ((L.premiseAt w b e a).mpr lo))
  have row := d.imageAbove cuts w rel a lo hi
  apply (L.imageAt w b e a).mp
  exact (d.element.transfer (wfImage n w) relA).mpr ((U.imageAt w b f (d.inc a)).mpr row)

include cuts in
theorem valid {b : B.Raw.A} (k : Kind b) (run : Runs b (pair z q) (num 1)) : L.Valid q := by
  cases k with
  | unions => exact d.union cuts run
  | powers => exact d.power cuts run
  | sep => exact d.separation cuts run
  | repl => exact d.replacement cuts run

end Adjacent
end LTF.DESCENT
