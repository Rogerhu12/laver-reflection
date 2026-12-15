import LTF.TOPNEAR.Install
import LTF.TOPNEAR.Written
import LTF.TOPNEAR.Protected
import LTF.TOPNEAR.Closed

/-! One step of a four-step allocation suffices for the segment
event. The other three need no assignment change. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}
variable {B : Test (fieldFrame c.series (finite g p) d)}

theorem run (tbl : Certified c g p v d) (hi : lt d H) (extra : lt (S d) H)
    (room : le (fresh k) d) (ch : lt a k) (free : Keeps B a)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w) (cuts : HasCuts w a)
    (prior : kept (verdict c g p v hi) a w.point) :
    ∃ w' z', Pinned.Step n w' z' ∧ B w' ∧ post c g p v hi a w' := by
  rw [numeral 3,add_comm,add_succ,← succ_add] at path
  obtain ⟨t,step,_⟩ := Pinned.Step.split path
  by_cases h : ∃ z i q e, Key z ∧ a = price z i q e
  · obtain ⟨z,i,q,e,key,rfl⟩ := h
    exact paid tbl extra room ch key free step ok cuts prior
  obtain ⟨z',short,_⟩ := Pinned.Step.split (n := n) (m := num 1) step
  refine ⟨w,z',short,ok,?_⟩
  intro z i q e key eq
  exact (h ⟨z,i,q,e,key,eq⟩).elim

theorem finish (sc : Scored c g p v hi k n u w.point o.point last.point)
    (step : Pinned.Step (num 3) o y₀) (slot : SlotAt o (num 1) bottom)
    (ok : (slots g p).ok h bottom) (cuts : HasCuts o k)
    (done : ∀ a, lt a k → post c g p v hi a o) (z : M) (key : Key z) :
    SegmentAt k (bit u) z :=
  ⟨defaultAt sc slot ok cuts key,closedAt sc step slot.1 cuts key,tv sc done key⟩

end LTF.TOPJOIN.Near

namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X k d v b : M}
  {T : Table s t} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}

noncomputable def neighbor (tbl : Certified c g p v d) (hi : lt d H)
    (extra : lt (S d) H) (_base : le (num 20) d) (room : le (DESCENT.Trial.fresh k) d) :
    Neighbor c g p d k v hi where
  post := Near.post c g p v hi
  written := Near.written tbl hi room
  protectedAt := Near.protectedAt v hi room
  skip := Near.skip v hi
  run ch _ := Near.run tbl hi extra room ch
  finish := Near.finish

#print axioms neighbor
end LTF.TOPJOIN
