import LTF.TOPNEAR.Package

/-! Build the three-step drive directly from the synchronized chain.
The initial segment and arithmetic payments share the original bound. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X J d b v k n D : M}
  {T : Table s t} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X} {hi : lt d H}

theorem scored (sync : Synced T h H l X J) (tbl : Certified c g p v d)
    (logic : Legal c g p v hi) (pos : lt (num 1) h) (base : le (num 20) d)
    (extra : lt (S d) H) (room : le (fresh k) d) (width : le (pair (num 20) k) d)
    (len : le (cost D k n) l) (A : Extra c.series (finite g p) d k v hi)
    (N : Neighbor c g p d k v hi) :
    ∃ (u : M) (w z last : Site c.series (finite g p) d),
      Scored c g p v hi k n u w.point z.point last.point ∧ Marks D k (bit u) ∧
      A.init z ∧ (∀ i, lt i k → A.post i z) ∧
      Pinned.Step (num 1) w z ∧ Pinned.Step n z last := by
  obtain ⟨f,_,drive⟩ := sync.third
  have lim : le (stage D 20) l := le_trans (le_add_right ..) len
  obtain ⟨R⟩ := prepare (L := c.series) g p drive pos lim
  exact Joint.complete R tbl hi base extra room width len A N

#print axioms scored
end LTF.TOPJOIN
