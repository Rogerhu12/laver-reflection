import LTF.TOP3.FullEncode

/-! The shift uses two guards above the matrix depth. Both guards
fit below the actual uniqueness clause even when the matrix has
nonstandard depth. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


theorem matrixRoom (high : lt d H) (low : lt (precondition a) d) :
    lt (S (S (S (depth a)))) H := by
  have k := affordable high (argR (subLow low))
  unfold uniqueCode witness existsC conj at k
  rw [depthNeg,depthAll,depthNeg,depthNeg,depthImp] at k
  apply lt_of_le_of_lt _ k
  apply Wire.succMono
  apply Wire.succMono
  apply Wire.succMono
  exact le_trans (le_add_right _ _)
    (le_trans (le_of_lt (lt_succ_self _)) (le_trans (le_of_lt (lt_succ_self _))
      (le_trans (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _)))))

theorem fullFailure (tbl : Certified c g p v d)
    (logic : Legal c g p v hi)
    (ok : WF a) (small : lt (output a) d) (low : lt (precondition a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi (lowMatrix low).1 a₀ y)
    (total : (verdict c g p v hi (precondition a)).pos w)
    (track : Following w y (output a) (num 1) u j)
    (t : Alt (num 0) u o) (z₁ : Env.At d b u.arg (num 1) z)
    (hit : (verdict c g p v hi (Names.holds (num 0) (input a))).pos o)
    (yes : (verdict c g p v hi a).pos o)
    (no : (contains g p).deny.holds (z,P.push j y) u.col)
    (step : Point.Step (num 19) o w') : False := by
  obtain ⟨x,hx⟩ := fullEncode tbl hi (lowMatrix low).1 ok small source track t z₁
    (argL (subLow low)) hit yes
  let base := previous w u track.row track.edge
  have ready := raiseVerdict hi low track.row track.edge total
  obtain ⟨_,path⟩ := copySteps (w := base) step t.1 t.2.1
  have l : le (depth a) (S (S (depth a))) :=
    le_trans (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _))
  have m := Wire.succMono (Wire.succMono (zero_le (depth a)))
  exact fullReject (w := base) rep (matrixRoom hi low) l m (Env.Good.ok w.valid source)
    w.valid track.row track.edge track.fits rfl source tbl logic ok low
    (fun u => (matrixAt_iff hi (lowMatrix low).1 u).mp) path ready hx no

#print axioms matrixRoom
#print axioms fullFailure
end LTF.TOP3.Command.Heredity.Expiry