import LTF.TOP3.NameWorld
import LTF.TOP3.ColumnPaths

/-! Quantification over the actual start and end worlds of the
same internal interval is arithmetic for either sign. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v X : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

def Delivers (L : Series T h H l) (p : lt (num 0) h) (v : M) (hd : lt d H)
    (yes : Bool) (n c a : M) :=
  lt c d → ∀ {w z : World L p d}, (frame L p d).Step n w z → w.arg = a →
    (if yes then (signs L p v hd c).pos z else (signs L p v hd c).neg z)

private theorem deliveryDef {U : M → M → M → M → Prop}
    (u : Definable₄ U) (v d r : M) :
    Definable₄ (fun n k a (_ : M) => lt k d → ∀ i j, U n i j a →
      mark v (pair k r) (addr (add i n) j a)) := by
  unfold Definable₄ addr
  apply dp_imp
  · exact dp_lt (dt_var 1) (dt_const _)
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₄ u (dt_var 2) (dt_var 1) (dt_var 0) (dt_var 4)
  exact dp_mark (dt_const _) (dt_pair (dt_var 3) (dt_const _))
    (dt_pair (dt_add (dt_var 1) (dt_var 2)) (dt_pair (dt_var 0) (dt_var 4)))

theorem deliversDef (c : Chain T h H l X) (g : written c.series p v d)
    (hd : lt d H) (yes : Bool) :
    Definable₄ (fun n k a (_ : M) => Delivers c.series p v hd yes n k a) := by
  have eq : Delivers c.series p v hd yes =
      (fun n k a => lt k d → ∀ i j, Inside c.series (domain T p d) n i j a →
        mark v (pair k (num (if yes then 0 else 1))) (addr (add i n) j a)) := by
    funext n k a
    apply propext
    constructor
    · exact fun f low => (Command.endpoint (x := a) (n := n) g hd low yes).mp (f low)
    · exact fun f low => (Command.endpoint (x := a) (n := n) g hd low yes).mpr (f low)
  rw [eq]
  have dom : Definable₂ (domain T p d).ok := (Env.liftFinite (finite T p) d).dom
  exact deliveryDef (insideDef (P := domain T p d) c dom) v d _

#print axioms deliversDef
end LTF.TOP3.Command.Names
