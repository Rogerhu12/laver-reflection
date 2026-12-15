import LTF.TOPJOIN.WireDef
import LTF.TOPJOIN.Absence
import LTF.TOPJOIN.SeedDef

/-! One conditional graph event for each name in each direction. -/
namespace LTF.TOPJOIN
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
  {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}

theorem forwardOld (x : M) : lt (address 1 x lower) (forward x) :=
  lt_trans (snd_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

theorem forwardMoved (x : M) : lt (shift x) (forward x) :=
  lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

theorem backwardOld (x : M) : lt (address 1 x graph) (backward x) :=
  lt_trans (snd_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

theorem forwardUnique (e : forward x = forward y) : x = y :=
  (pair_inj (pair_inj (pair_inj (pair_inj e).2).2).1).2

theorem backwardUnique (e : backward x = backward y) : x = y :=
  (pair_inj (pair_inj (pair_inj e).2).2).1

theorem separatedEvents (x y : M) : forward x ≠ backward y :=
  fun e => differentTag (by decide : 0 ≠ 1) _ _ (pair_inj e).2

def Sending (v : M) (hi : lt d H) (f x : M) (w : Site c.series (finite g p) d) :=
  Absent v hi x lower w ∨
    Wired f x (slotC (forward x)) (slotA (forward x)) (slotB (forward x)) w

def Receiving (v : M) (hi : lt d H) (f x : M) (w : Site c.series (finite g p) d) :=
  Absent v hi x graph w ∨
    Wired f (slotA (backward x)) x (slotB (backward x)) (slotC (backward x)) w

def GraphEvent (v : M) (hi : lt d H) (f i : M) (w : Site c.series (finite g p) d) :=
  (∀ x, i = forward x → Sending v hi f x w) ∧ (∀ x, i = backward x → Receiving v hi f x w)

theorem GraphEvent.later (s : GraphEvent v hi f i w) (m : Pinned.Step n w o) :
    GraphEvent v hi f i o :=
  ⟨fun x h => (s.1 x h).imp (fun e => e.later m) (fun e => e.later m),
    fun x h => (s.2 x h).imp (fun e => e.later m) (fun e => e.later m)⟩

theorem GraphEvent.move (s : GraphEvent v hi f i w)
    (drive : Drive c.series (num 3) f) (m : Pinned.Move w o) :
    GraphEvent v hi f i o :=
  ⟨fun x h => (s.1 x h).imp (fun e => e.move m) (fun e => e.move drive m),
    fun x h => (s.2 x h).imp (fun e => e.move m) (fun e => e.move drive m)⟩

theorem Pending.spare (p : Pending i j) : Spare j := by
  rcases p with ⟨a,_,t⟩|t|e
  · exact t.spare
  · exact AnySlot.spare (.inr (.inl t))
  exact AnySlot.spare (.inr (.inr e))

theorem GraphEvent.keep (s : GraphEvent v hi f i w) (small : lt i k)
    (room : le (fresh k) d) (p₀ : Pending i j)
    (e : Pinned.alter (Env.edit (finite g p) d) j w o) :
    GraphEvent v hi f i o := by
  have low := p₀.spare.2.2.1
  have gr := p₀.spare.2.2.2
  have A := p₀.hidden (by decide : 7 ≤ 7) (by decide)
  have B := p₀.hidden (by decide : 7 ≤ 8) (by decide)
  have C := p₀.hidden (by decide : 7 ≤ 9) (by decide)
  constructor
  · rintro x rfl
    rcases s.1 x rfl with n|t
    · exact .inl (n.keep (lt_trans (forwardOld x) small) room (lt_trans (forwardOld x) p₀.high) e)
    exact .inr (t.keep e (p₀.low (le_of_lt (lt_trans addressLeft (forwardOld x))))
      C A B low gr)
  rintro x rfl
  rcases s.2 x rfl with n|t
  · exact .inl (n.keep (lt_trans (backwardOld x) small) room (lt_trans (backwardOld x) p₀.high) e)
  exact .inr (t.keep e A (p₀.low (le_of_lt (lt_trans addressLeft (backwardOld x))))
    B C low gr)

#print axioms GraphEvent.keep
end LTF.TOPJOIN
