import LTF.TOPNEAR.Sync
import LTF.TOPNEAR.Membership

/-! All required parameter membership decisions are already on the
tape when a segment witness is due. A failed decision remains useful
as the second alternative of the record. -/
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

theorem atomic : ¬ Binder (token (M := M)) := by
  rintro ⟨i,q,r⟩
  exact (by decide : (1 : Nat) ≠ 4) (num_inj.mp (pair_inj r).1)

theorem inspect (tbl : Certified c g p v d) (room : le (fresh k) d)
    (ch : lt (price z i q e) k) (slot : SlotAt w z y)
    (prior : kept (verdict c g p v hi) (price z i q e) w.point) :
    (∃ j x, Lookup e j x ∧ lose v hi w token (entry x z)) ∨ Inside w e y := by
  by_cases h : ∃ j x, Lookup e j x ∧ lose v hi w token (entry x z)
  · exact .inl h
  right
  intro j x t a s
  have cost := witnessParam z (pair (quant i q) e) t
  have alt : win v hi w token (entry x z) ∨ lose v hi w token (entry x z) :=
    (prior.2 _ cost).imp yesAt.mp (askAt atomic).mp
  have one := lt_trans (aboveOne z i q e) (cheap ch room)
  exact (mem tbl hi (tokenLow ch room) one s slot).mp
    (alt.resolve_right (fun bad => h ⟨j,x,t,bad⟩))

theorem offered (prior : kept (verdict c g p v hi) (price z i q e) w.point) :
    win v hi w (quant i q) e ∨
    ∃ f, Change e i (fresh (pair (quant i q) e)) f ∧ lose v hi w q f :=
  (prior.2 _ (queryLow z i q e)).imp yesAt.mp askBinder.mp

theorem record (r : Reply (win v hi w) (lose v hi w)
    (price z i q e) z i q e) : post c g p v hi (price z i q e) w := by
  intro z' i' q' e' _ g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := priceOnly g
  exact r

#print axioms inspect
#print axioms offered
end LTF.TOPJOIN.Near
