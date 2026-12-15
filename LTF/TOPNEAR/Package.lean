import LTF.TOPNEAR.Core
import LTF.TOPJOIN.Begin
import LTF.TOPJOIN.Orbit
import LTF.TOPJOIN.Complete

/-! Read all seven geometric observations from a single paid prefix.
The sign mask and both endpoints stay in the same trial. -/
namespace LTF.TOPJOIN.Joint
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {N : Neighbor c g p d k v hi} {B : Test (fieldFrame c.series (finite g p) d)}

theorem marks (N : Neighbor c g p d k v hi)
    (sc : Scored c g p v hi k n u w.point o.point last.point)
    (seed : Seed R o) (step : Pinned.Step (num 3) o y₀)
    (done : ∀ i, lt i k → post R N i o) : Marks D k (bit u) := by
  have matchedAt := matched done
  have seg := N.finish sc step seed.2.1 R.bottomOk (seed.cuts matchedAt)
    (fun i r => (done i r).2.1)
  have links := graphFinish sc matchedAt (fun i r => (done i r).2.2)
  exact ⟨mapsAt sc seed matchedAt step,seg first (.inl rfl),
    seg lower (.inr (.inl rfl)),seg upper (.inr (.inr rfl)),movesAt sc seed matchedAt,links⟩

theorem complete (R : Apparatus c.series g p D f)
    (tbl : Certified c g p v d) (hi : lt d H)
    (base : le (num 20) d) (extra : lt (S d) H)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d)
    (len : le (cost D k n) l) (A : Extra c.series (finite g p) d k v hi)
    (N : Neighbor c g p d k v hi) :
    ∃ (u : M) (w z last : Site c.series (finite g p) d),
      Scored c g p v hi k n u w.point z.point last.point ∧ Marks D k (bit u) ∧
      A.init z ∧ (∀ i, lt i k → A.post i z) ∧
      Pinned.Step (num 1) w z ∧ Pinned.Step n z last := by
  let J := core R N tbl room width
  have start : ∃ w z : Site c.series (finite g p) d,
      priced (add k (add (num 6) n)) w z ∧ lt (num 3) w.point.time ∧ J.init w :=
    seedAt R base len
  obtain ⟨u,w,z,y,last,sc,t,step,tail,bill⟩ :=
    completed (chain := c) J A tbl extra room start
  have seed : Seed R z := bill.1.1
  have done : ∀ i, lt i k → post R N i z := fun i r => (bill.2.1 i r).1
  exact ⟨u,w,z,last,sc,marks N sc seed step done,bill.1.2,fun i r => (bill.2.1 i r).2,t,tail⟩

#print axioms marks
#print axioms complete
end LTF.TOPJOIN.Joint
