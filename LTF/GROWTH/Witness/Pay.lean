import LTF.GROWTH.Witness.Census
import LTF.TOPNEAR.Core

/-! The graph auxiliary positions are unused at a minimum price.
Install the selected number and its predecessor there. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {R : Ramp L x} {pos : lt (num 0) h} {A : Apparatus L g p D f}
open LTF.DESCENT.Trial (fresh freshAbove kept)

theorem request (R : Ramp L x) (seed : Seed A w)
    (width : le (pair (num 20) k) d) (lo : lt (pick j) k)
    (free : ∀ i, CoreSlot (pick j) i → Keeps B i)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Report x j y := by
  have small := lt_trans (snd_lt_pair (num 10) j) lo
  have bound := lt_of_lt_of_le (lt_trans small (snd_lt_pair _ _)) width
  obtain ⟨a,t⟩ := readSlot w bound
  obtain ⟨i,y,z,r,m,e,col,arg,selected⟩ :=
    selectRow p (probeDef g p) R (oldOk g t.ok) path
  have atY : SlotAt y j (P.push i a) := by
    have sm : lt (T.action i (w.point.col (num 0))) s := by
      have v := y.point.front.bound (zero_le _)
      rw [col] at v
      exact v
    unfold SlotAt
    rw [arg]
    exact Env.moved (finite g p) w.point.valid r sm t
  have yes := B.cov m ok
  rcases selected with no|⟨u,l,h,no⟩
  · exact ⟨y,z,e,yes,_,atY,.inl no⟩
  obtain ⟨v,prev⟩ := prev u
  have uo := oldPresent g p (R.fit y l)
  have vo := oldPresent g p (R.fit y (le_trans prev.low l))
  obtain ⟨y',z',s,t',_,installed⟩ := insertThree width lo (seed.move m) e yes free uo vo vo
  refine ⟨y',z',s,t',_,installed.earlier (snd_lt_pair ..) atY,
    .inr ⟨u,v,l,prev,installed.slot₀,installed.slot₁,?_,?_⟩⟩
  · rw [installed.col]
    exact h
  rw [installed.col]
  exact no

variable {hi : lt d H} {N : Neighbor c g p d k v hi}
  {S : Apparatus c.series g p D f} {W : Ramp c.series x}

noncomputable def post (S : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (W : Ramp c.series x) (i : M) :=
  (Joint.post S N i).both (census g p W (lt_trans zero_lt_one S.pos) d i)

theorem postWritten (S : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (W : Ramp c.series x) (tbl : Certified c g p v d) (room : le (fresh k) d) :
    Indexed (post S N W) k := by
  have a : TOPJOIN.Written (fun i w => Joint.post S N i w) k := Joint.written S N tbl room
  exact a.both (censusDef c g p W (lt_trans zero_lt_one S.pos) d k)

theorem postKeep (S : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (W : Ramp c.series x) (room : le (fresh k) d) (lo : lt i k) (r : Pending i j) :
    Keeps (post S N W i) j :=
  fun e a => ⟨Joint.keep S N room lo r e a.1,
    censusKeep g p W (lt_trans zero_lt_one S.pos) d r e a.2⟩

variable {B' : Test (fieldFrame c.series (finite g p) d)}
    {w' last' : Site c.series (finite g p) d}

theorem pay (S : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (W : Ramp c.series x) (tbl : Certified c g p v d) (room : le (fresh k) d)
    (width : le (pair (num 20) k) d)
    (r : lt i k) (free : ∀ x, CoreSlot i x → Keeps B' x)
    (path : Pinned.Step (add (num 4) n) w' last') (ok : B' w')
    (seed : Seed S w') (old : ∀ a, lt a i → post S N W a w')
    (signs : kept (verdict c g p v hi) i w'.point) :
    ∃ y z, Pinned.Step n y z ∧ B' y ∧ post S N W i y := by
  by_cases tag : ∃ j, i = pick j
  · obtain ⟨j,rfl⟩ := tag
    obtain ⟨y,z,e,u,v⟩ := request W seed width r free path ok
    refine ⟨y,z,e,u,⟨fun k h => (differentTag (by decide : 10 ≠ 1) _ _ h).elim,
      N.skip (differentTag (by decide : 10 ≠ 5) j),
      graphSkip (differentTag (by decide : 10 ≠ 6) j)⟩,?_⟩
    intro k t
    rw [← (pair_inj t).2]
    exact v
  obtain ⟨y,z,e,u,v⟩ := Joint.advance S N tbl room width r free path ok seed
    (fun a l => (old a l).1) signs
  exact ⟨y,z,e,u,v,fun j h => (tag ⟨j,h⟩).elim⟩

#print axioms pay
end LTF.GROWTH.Witness
