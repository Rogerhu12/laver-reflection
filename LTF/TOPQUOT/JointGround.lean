import LTF.TOPQUOT.JointSupport

/-! A single scored assignment supplies the logical and set-theoretic
part of the joint predicate. Its width may strictly exceed the addresses
needed for syntax, leaving the additional slots available. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.DESCENT
open LTF.TOP3.Command LTF.TOP3.Command.Heredity.Expiry
open LTF.TOP3.Command.Heredity (Graded)
variable {M : Type} [Ops M] [IsPA M] {s t h b k v d H X l u : M}
  {T : E.Coded.PAQuery.Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w o last : Assign c g p d}

theorem scoredGround (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 1) h) (height : lt k h) (budget : le (num Trial.supportCost) k)
    (base : le (num 20) d) (sc : Trial.Scored c g p v hi k k u w o last) :
    Ground k (bit u) := by
  have mark := le_of_lt (lt_of_lt_of_le (num_lt.mpr (by decide : 2 < 20)) base)
  refine ⟨Trial.diagram sc,?_,Trial.localApart sc,
    Trial.localExtra Trial.paySupport sc logic height budget⟩
  intro q z e src small low
  exact sc.valid low (le_of_lt small)
    (Trial.paysSource tbl logic pos mark q z (Trial.lowCode low sc.room) src)

#print axioms scoredGround
end LTF.TOPQUOT
