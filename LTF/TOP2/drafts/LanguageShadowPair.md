import LTF.TOP2.LanguageShadowRead

/-!
# Signs for distinctness and equality of extensions

The witnesses are fixed before either implication is tested.
The assignment may then change the challenged label arbitrarily.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shadow
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def same (k r i : M) := quant i (iffC (holds i k) (holds i r))

def apart (k r i : M) := conj (opposite (equal k r)) (same k r i)

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (S (S (num 0))) h) (tall : le (num 5) H)
    (rep : Ready w a) (tr : Shelter.Pin w a k u j)
    (two : atOld u r (beta (S (S (num 0)))))
include tbl logic pos tall rep tr two

theorem sameAt (lo : lt (same k r i) d) (ki : k ≠ i) (ri : r ≠ i)
    (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (same k r i)).pos o := by
  have p₀ := lt_trans (zero_lt_succ _) pos
  let D := follow w rep k r p₀
  apply logic.allYes (D := D) (k := 4) lo step ⟨⟨j,tr⟩,two⟩
  rintro u' x y time ⟨⟨q,pin⟩,old⟩ edit
  have kept : D x :=
    ⟨⟨q,pin.edit ki edit⟩,(show atOld u' r _ from old).edit edit ri⟩
  obtain ⟨m,first,last⟩ := Frame.parts (i := 2) (j := 2) time
  have l := subLow lo
  have e := iffLow l
  rw [numeral 1] at first
  apply logic.andYes l last
  · apply (logic.imp (conjLow l).1).abstracted (P := D) _ first kept
    rintro s t run ⟨⟨⟨q,pin⟩,old⟩,yes,no⟩
    exact collected tbl hi pos tall e.1 e.2 rep pin old run yes no
  apply (logic.imp (conjLow l).2).abstracted (P := D) _ first kept
  rintro s t _ ⟨⟨⟨q,pin⟩,old⟩,yes,no⟩
  exact original tbl hi pos tall e.1 e.2 rep pin old yes no

theorem separated (lo : lt (opposite (equal k r)) d) (step : Point.Step (num 1) u o) :
    (verdict c g p v hi (opposite (equal k r))).pos o := by
  have p₀ := lt_trans (zero_lt_succ _) pos
  rw [logic.flip lo]
  apply (verdict c g p v hi (equal k r)).reject.now
    (P := follow w rep k r p₀) _ step ⟨⟨j,tr⟩,two⟩
  rintro z ⟨⟨q,pin⟩,old⟩ yes
  have here : atOld z r (beta (S (S (num 0)))) := old
  exact distinct p₀ tall rep pin here.2
    ((fullEq (w := z) tbl hi (insideNeg lo) pin.value here.1).mp yes)

theorem apartAt (lo : lt (apart k r i) d) (ki : k ≠ i) (ri : r ≠ i)
    (step : Point.Step (num 7) u o) :
    (verdict c g p v hi (apart k r i)).pos o := by
  obtain ⟨m,first,last⟩ := Frame.parts
    (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 5) (j := 2) step
  obtain ⟨v',one,more⟩ := Frame.parts (i := 1) (j := 4) first
  exact logic.andYes lo last
    ((verdict c g p v hi _).pos.stable more
      (separated tbl logic pos tall rep tr two (conjLow lo).1 one))
    (sameAt tbl logic pos tall rep tr two (conjLow lo).2 ki ri first)

end

#print axioms sameAt
#print axioms apartAt
end LTF.TOP3.Command.Heredity.Expiry.Shadow
