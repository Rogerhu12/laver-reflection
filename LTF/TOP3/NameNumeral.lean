import LTF.TOP3.NameOmission

/-! A single ordinary numeral parameter works at every image.
Only the currently challenged set need be examined for a gap. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a : M}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem numeralBody (hc : lt (naturalBody a i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (q : Load w a (beta n)) (e : (frame L p d).Step (num 12) w z) :
    (signs L p v hd (naturalBody a i j k r)).pos z := by
  unfold naturalBody at hc ⊢
  have hi : lt i d := lt_trans (lt_trans (lt_trans (fst_lt_pair ..)
    (snd_lt_pair ..)) (snd_lt_pair ..)) (argR (argR hc))
  obtain ⟨x,b⟩ := get w hi
  obtain ⟨u,l,t⟩ := Frame.parts (i := 11) (j := 1) e
  by_cases m : mem (beta (num 0)) x
  · apply (f.imp hc).right t
    obtain ⟨_,h,suf⟩ := Frame.parts (i := 10) (j := 1) l
    have l' := argR hc
    by_cases y : mem (beta n) x
    · exact (f.imp l').right suf (memYes g hd (argR l') (q.stable h) (b.stable h) y)
    obtain ⟨o,co,yes,no⟩ := missingStep m y
    have fit := fits_iff.mpr (lt_of_le_of_lt co (fits_iff.mp q.ok.2.ordBound.2))
    exact (f.imp l').left suf (missingSucc g hd f (argL l') ij ik jk jr kr b fit yes no h)
  obtain ⟨_,h,suf⟩ := Frame.parts (i := 3) (j := 8) l
  exact (f.imp hc).left t ((signs L p v hd _).neg.stable suf
    (missingZero g hd f (argL hc) ij jr b m h))

theorem numeralYes (hc : lt (quant i (naturalBody a i j k r)) d)
    (ai : a ≠ i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (b : Load w a (beta n)) (e : (frame L p d).Step (num 13) w z) :
    (signs L p v hd (quant i (naturalBody a i j k r))).pos z := by
  apply f.allYes (k := 12) (D := naturalTest L p d a n) hc e b
  intro w u z step own hit
  have a' : Load w a (beta n) := own
  exact numeralBody g hd f (subLow hc) ij ik jk jr kr (a'.alt hit ai) step

#print axioms numeralYes
end LTF.TOP3.Command.Names
