/- Adapted for the G14 column construction from LTF/UG3/RankMap.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.CodedRank
import LTF.UG2.Column.Bridge
import LTF.UG2.Column.UpperBound

/-! Apply the projected comparison to the image of the truncated
hierarchy. The ordinal index and the level itself occupy different
slots, even though the ordinal index is a fixed point. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Relative (entries points)
open Height (D F)
open Descent (edge)
open EntryCanon (query)
open RankRule (H sub)
set_option maxRecDepth 8192

private def guarded := conj OpenB.elementary (entries 5 31 32 33 41 42 43)

private def readRecord : Rule guarded (imp (record 3 31 32 33) (record 4 41 42 43)) := by
  have h : Seq [guarded] guarded := Seq.top
  have t : Seq [guarded] (imp (conj OpenB.elementary (conj (query 5 31 41)
      (conj (query 5 32 42) (conj (query 5 33 43) (query 5 33 43)))))
      (imp (record 3 31 32 33) (record 4 41 42 43))) :=
    ((Seq.mp.liftTree (.generalize 34 (.generalize 44 applyRecord))).inst 33
      (by decide +kernel)).inst 43 (by decide +kernel)
  exact (t.mp (Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first
    (Seq.pair h.second.second.second h.second.second.second))))).intro.proof

private def transferred (j r w : Nat) := all 31 (all 32 (all 33 (all 41 (all 42 (all 43
  (imp (entries j 31 32 33 41 42 43) (imp (record r 31 32 33)
    (conj (conj (mem 42 w) (mem 43 w)) (record w 41 42 43)))))))))

private def preserve : Rule OpenB.elementary (transferred 5 3 4) := by
  let Γ := [record 3 31 32 33,entries 5 31 32 33 41 42 43,OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak.weak
  have p : Seq Γ (entries 5 31 32 33 41 42 43) := Seq.top.weak
  have d := (Seq.mp.liftTree Relative.locations).mp h
  have a : Seq Γ (imp (query 5 32 42) (conj (mem 32 3) (mem 42 4))) :=
    (d.inst 32 (by decide)).inst 42 (by decide)
  have b : Seq Γ (imp (query 5 33 43) (conj (mem 33 3) (mem 43 4))) :=
    (d.inst 33 (by decide)).inst 43 (by decide)
  have y := ((Seq.mp.liftTree readRecord).mp (Seq.pair h p)).mp Seq.top
  have u := Seq.pair (Seq.pair (a.mp p.second.first).second (b.mp p.second.second).second) y
  have x := Seq.gen 43 u.intro.intro (fresh (by decide +kernel))
  have x := Seq.gen 42 x (fresh (by decide +kernel))
  have x := Seq.gen 41 x (fresh (by decide +kernel))
  have x := Seq.gen 33 x (fresh (by decide +kernel))
  have x := Seq.gen 32 x (fresh (by decide +kernel))
  exact (Seq.gen 31 x (fresh (by decide +kernel))).intro.proof

private def moveJ : Rule (OpenB.elementary.change 5 108) (transferred 108 3 4) := by
  have d : Seq [] (all 5 (imp OpenB.elementary (transferred 5 3 4))) :=
    ⟨.generalize 5 preserve⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def moveV : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (transferred 108 3 107) := by
  have d : Seq [] (all 4 (imp (OpenB.elementary.change 5 108)
      (transferred 108 3 4))) := ⟨.generalize 4 moveJ⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def moveD : Rule MapCells.renamed (transferred 108 D 107) := by
  have d : Seq [] (all 3 (imp ((OpenB.elementary.change 5 108).change 4 107)
      (transferred 108 3 107))) := ⟨.generalize 3 moveV⟩
  exact (d.inst D (by decide +kernel)).proof

def imageEntries := conj (edge F 66 74) (conj (edge F 61 61) (edge F 62 75))
def evaluated := conj (points D 66 61 62) (record D 66 61 62)
def original := conj (mem 61 27) (query H 61 62)
private def resident := conj (valid 108 106) (conj (agrees F 108)
  (conj (edge F 27 106) (all 109 (imp (edge F 27 109) (eq 109 106)))))

private def compareMap : Rule resident (imp evaluated (imp imageEntries
    (conj (conj (mem 61 107) (mem 75 107)) (record 107 74 61 75)))) := by
  let Γ := [imageEntries,evaluated,resident]
  have h : Seq Γ resident := Seq.top.weak.weak
  have p : Seq Γ evaluated := Seq.top.weak
  have e : Seq Γ imageEntries := Seq.top
  have d := (Seq.mp.liftTree MapCells.lower).mp h.first.second.second.second.first
  have r := (Seq.mp.liftTree moveD).mp d
  have t : Seq Γ (imp (entries 108 66 61 62 74 61 75) (imp (record D 66 61 62)
      (conj (conj (mem 61 107) (mem 75 107)) (record 107 74 61 75)))) :=
    (((((r.inst 66 (by decide +kernel)).inst 61 (by decide +kernel)).inst 62 (by decide +kernel)).inst 74
      (by decide +kernel)).inst 61 (by decide +kernel)).inst 75 (by decide +kernel)
  have f : Seq Γ (all 80 (all 81 (imp (mem 80 D)
      (imp (edge F 80 81) (query 108 80 81))))) :=
    Alpha.convert ((Seq.mp.liftTree Relative.onGraph).mp h.second.first) (by decide)
  have v66 : Seq Γ (imp (mem 66 D) (imp (edge F 66 74) (query 108 66 74))) :=
    (f.inst 66 (by decide)).inst 74 (by decide)
  have v61 : Seq Γ (imp (mem 61 D) (imp (edge F 61 61) (query 108 61 61))) :=
    (f.inst 61 (by decide)).inst 61 (by decide)
  have v62 : Seq Γ (imp (mem 62 D) (imp (edge F 62 75) (query 108 62 75))) :=
    (f.inst 62 (by decide)).inst 75 (by decide)
  have u := t.mp (Seq.pair ((v66.mp p.first.first).mp e.first) (Seq.pair
    ((v61.mp p.first.second.first).mp e.second.first)
    ((v62.mp p.first.second.second).mp e.second.second)))
  exact (u.mp p.second).intro.intro.intro.proof

def preservedBound : Rule (eligible F) (imp Square.readyRank (imp original
    (imp evaluated (imp imageEntries (sub 75 62))))) := by
  let Γ := [imageEntries,evaluated,original,Square.readyRank,resident]
  have h : Seq Γ resident := Seq.top.weak.weak.weak.weak
  have a := (Seq.mp.liftTree Relative.targetModel).mp h.first
  have b := (((Seq.mp.liftTree compareMap).mp h).mp Seq.top.weak).mp Seq.top
  have d : Seq Γ Square.readyRank := Seq.top.weak.weak.weak
  have u := (((Seq.mp.liftTree upperBound).mp d).mp Seq.top.weak.weak).mp a.first
  have w := ((u.mp b.first).mp b.second).intro.intro.intro.intro
  exact (Height.unpack [106,107,108] w (by decide)).intro.proof

end LTF.UG2.Column.Projection
