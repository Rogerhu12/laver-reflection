import LTF.GROWTH.Witness.Seal
import LTF.GROWTH.Witness.Pay
import LTF.TOPNEAR.Realized

/-! The same set of paid positions witnesses both the geometric
marks and the new census. Neither the price nor the height changes. -/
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
open LTF.DESCENT.Trial (fresh Scored)
variable {hi : lt d H} {U : Apparatus c.series g p D f}

noncomputable def core (J : Root U x)
    (N : Neighbor c g p d k v hi) (tbl : Certified c g p v d)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) :
    Core c.series (finite g p) d k v hi where
  init := openAt J d
  post := post U N J.short
  initDef := openDef J d
  postDef := postWritten U N J.short tbl room
  initKeep _ e := openKeep J d e.spare (permanent e)
  startKeep e := openKeep J d e.spare (permanentAux e)
  postKeep r t e := postKeep U N J.short room (lt_trans r t) (Pending.later r e)
  postAux r e := postKeep U N J.short room r (Pending.aux e)
  postFresh r := postKeep U N J.short room r (Pending.fresh _)
  advance r free path ok seed old signs :=
    pay U N J.short tbl room width r free path ok seed.1 old signs

structure Findings (D x k : M) (o : Site L (finite g p) d) : Prop where
  marks : ∃ f, ∃ A : Apparatus L g p D f, ∃ J : Root A x,
    Initial J o ∧ Matched f k o ∧ ∃ y, Pinned.Step (num 3) o y
  reports : ∀ j, lt (pick j) k → Report x j o

theorem scored (sync : Synced T h H l X q) (W : Ramp c.series x)
    (tbl : Certified c g p v d) (hi : lt d H) (pos : lt (num 1) h)
    (base : le (num 20) d) (extra : lt (S d) H) (large : lt (num 1) k)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d)
    (len : le (cost D k n) l) (E : Extra c.series (finite g p) d k v hi) :
    ∃ u, ∃ w z last : Site c.series (finite g p) d,
      Scored c g p v hi k n u w.point z.point last.point ∧ Marks D k (bit u) ∧
      E.init z ∧ (∀ i, lt i k → E.post i z) ∧ Findings D x k z := by
  obtain ⟨f,_,drive⟩ := sync.third
  have lim : le (stage D 20) l := le_trans (le_add_right ..) len
  obtain ⟨U⟩ := prepare (L := c.series) g p drive pos lim
  obtain ⟨cap,rep⟩ := makeBand c.series g p (lt_trans zero_lt_one pos) U.rootLimit
  let J : Root U x := ⟨W,cap,rep⟩
  let N := neighbor tbl hi extra base room
  let C := core J N tbl room width
  have start : ∃ w z : Site c.series (finite g p) d,
      priced (add k (add (num 6) n)) w z ∧ lt (num 3) w.point.time ∧ C.init w :=
    freshStart J large width len
  obtain ⟨u,w,z,y,last,sc,_,step,_,bill⟩ :=
    completed (chain := c) C E tbl extra room start
  have seed : Initial J z := bill.1.1
  have done : ∀ i, lt i k → Joint.post U N i z := fun i r => (bill.2.1 i r).1.1
  refine ⟨u,w,z,last,sc,Joint.marks N sc seed.1 step done,bill.1.2,
    fun i r => (bill.2.1 i r).2,⟨f,U,J,seed,Joint.matched done,y,step⟩,?_⟩
  intro j r
  exact (bill.2.1 _ r).1.2 j rfl

#print axioms scored
end LTF.GROWTH.Witness
