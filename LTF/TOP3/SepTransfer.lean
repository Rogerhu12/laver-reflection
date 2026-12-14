import LTF.TOP3.SepDynamic
import LTF.TOP3.SepGood
import LTF.TOP3.CommandTrial
import LTF.TOP3.CommandPaid

/-! For the original singleton ZF tape and any trial at its actual
count, the old bottom interpretation is good, but the command test
on the ordinal and bag names fails even with the full literal cost.
No hypothesis of an accepted host or a selected valuation is needed. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.TOP3.Command LTF.TOP3.Command.Names
open LTF.E.Coded.PAQuery (Table Digit ColumnM sat_read sat_column)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

def claim (M : Type) [Ops M] := (num instanceZF.form.code : M)
def origin (M : Type) [Ops M] := one 7 (num instanceZF.code : M)
def tape (M : Type) [Ops M] := singleton (claim M) (origin M)

private theorem single (z : B.ZAx) :
    Checked (singleton (num z.form.code) (one 7 (num z.code : M))) (num z.form.code) := by
  have h : Checked (num (B.tapeCode (B.single (.zf z) z.form)) : M) (num z.form.code) :=
    High.tapeOk (B.single_correct (o := .zf z) rfl)
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons] at h
  exact h

theorem checkedTape : Checked (tape M) (claim M) := single instanceZF

theorem notValid (g : written L p v d) (hd : lt d H)
    (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
    (low : lt (claim M) d) (hi : lt (num 2) h) (len : le (add (num 28) n) l) :
    ¬ LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) n (claim M) := by
  intro ok
  obtain ⟨x,a,_⟩ := Names.seed L p d
  obtain ⟨w,z,e,_⟩ := Point.start L (domain T p d) a len
  obtain ⟨u,pre,last⟩ := (frame L p d).split e
  exact ok last ⟨trivial,dynamicNo g hd f low hi pre⟩

theorem noCharge (g : written L p v d) (hd : lt d H)
    (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
    (hit : Wire.Occurs d (claim M) (origin M))
    (hi : lt (num 2) h) (len : le (add d (num 323)) l) :
    H6.Pieces.Good (claim M) ∧ ¬ InitialCost d (Test.top (frame L p d)) (signs L p v hd) 7 := by
  have small : le (tape M) d := belowHost hit
  have low := lt_of_lt_of_le (Wire.checkedLow checkedTape) small
  have cost : le (Wire.price (claim M) (origin M)) d :=
    le_trans (le_trans (le_add_right _ _) (Wire.amountRoom ..)) small
  have room : le (add (num 28) (Wire.price (claim M) (origin M))) l := by
    rw [add_comm]
    exact le_trans (Wire.plusMono cost (le_of_lt (num_lt.mpr (by decide : 28 < 323)))) len
  exact ⟨bottomGood,fun yes => notValid g hd f low hi room
    (yes _ _ hit checkedTape)⟩

theorem offsetHigh (η : Fin 33 → M) (ok : sat η LTF.D.Internal.Supply.slots.checked)
    (mid : lt (num 1) (η 27)) : lt (num 2) (S (η 21)) := by
  have facts := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [LTF.D.Internal.Supply.Fields.facts,sat_and] at facts
  have a : ColumnM (η 27) (η 26) (η 28) := (sat_column ..).mp facts.2.2.2.1
  have b : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp facts.2.2.1.2.1
  have f := makeFront a (saved (lt_trans zero_lt_one mid) a) (zero_le _)
  have gt := f.inc mid (le_refl _)
  rw [read_eq b] at gt
  have lo := f.inc zero_lt_one (le_of_lt mid)
  rw [numeral 1,numeral 0]
  exact succ_lt_succ (lt_of_le_of_lt (succ_le_of_lt (lt_of_le_of_lt (zero_le _) lo)) gt)

theorem atCount (η : Fin 33 → M) (ok : sat η LTF.D.Internal.Supply.slots.checked) (a b : M)
    (cnt : η 32 = add (add (tape M) (num 323)) (add b a)) :
    let T := actual η ok
    let p := zero_lt_succ (η 21)
    let d := tape M
    Checked d (claim M) ∧ H6.Pieces.Good (claim M) ∧
    ∃ L : Series T (S (η 21)) (η 27) (S (η 32)), ∃ hd : lt d (η 27), ∃ v,
      written L p v d ∧
      Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under ∧
      ¬ InitialCost d (Test.top (frame L p d)) (signs L p v hd) 7 := by
  obtain ⟨high,c⟩ := Command.checked η ok
  have size : le (add (tape M) (num 323)) (η 32) := by
    rw [cnt]
    exact le_add_right _ _
  have mid : lt (num 1) (η 27) := lt_of_lt_of_le (num_lt.mpr (by decide : 1 < 323))
    (le_trans (le_add_left _ _) (le_trans size (le_of_lt high)))
  have hd := lt_of_le_of_lt (le_trans (le_add_right _ _) size) high
  obtain ⟨v,g,f⟩ := Names.compile c.toChain (zero_lt_succ _) hd
  have hit : Wire.Occurs (tape M) (claim M) (origin M) := ⟨_,_,drops_start _⟩
  have r := noCharge g hd f hit (offsetHigh η ok mid) (le_of_lt (lt_succ.mpr size))
  exact ⟨checkedTape,r.1,_,hd,v,g,f,r.2⟩

#print axioms noCharge
#print axioms atCount
end LTF.TOP3.Sep
