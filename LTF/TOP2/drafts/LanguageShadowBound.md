import LTF.TOP2.LanguageShadowHeight
import LTF.TOP2.BranchFullOrdinal

/-!
# The old two is transitive as well as short

Both comparisons start with the same representative and assignment.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shadow
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def boundC (r i j k : M) := conj (heightC r i j k) (Blocks.closedC r i j)

theorem boundAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (S (S (num 0))) h) (lo : lt (boundC r i j k) d)
    (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k)
    (own : atOld w r (beta (S (S (num 0))))) (step : Point.Step (num 8) w o) :
    (verdict c g p v hi (boundC r i j k)).pos o := by
  have small := lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) pos)
  obtain ⟨u,time,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 6) (j := 2) step
  apply logic.andYes lo last
  · exact heightAt tbl logic small (conjLow lo).1 ri rj rk own time
  obtain ⟨_,start,rest⟩ := Frame.parts (i := 5) (j := 1) time
  have read : Blocks.Reads w r (num 0) (S (S (num 0))) := Blocks.readsOld own
  exact (verdict c g p v hi _).pos.stable rest
    (Blocks.closedAt tbl logic (conjLow lo).2 ri rj small read start)

#print axioms boundAt
end LTF.TOP3.Command.Heredity.Expiry.Shadow
