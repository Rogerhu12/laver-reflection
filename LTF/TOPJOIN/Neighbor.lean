import LTF.TOPJOIN.Transfer
import LTF.TOPJOIN.ReadMarks

/-! Interface for the three Tarski–Vaught events. A name of a
segment records its support and the time at which its own name
is available, three steps later. -/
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
  {hi : lt d H} {R : Apparatus c.series g p D f} {e' : M}

def Key (z : M) := z = first ∨ z = lower ∨ z = upper

structure Earlier (w : Site L (finite g p) d) (i z : M) : Prop where
  old : lt (add i (num 3)) w.point.time
  stored : ∃ y, SlotAt w z y ∧ Graph.Cut g p (w.atTime i (num 0))
    (w.atTime (add i (num 3)) (num 0)) y

def HasCuts (w : Site L (finite g p) d) (k : M) :=
  ∀ z, Key z → lt z k → ∃ i, Earlier w i z

structure Neighbor (c : Chain T h H l X) (g : Graded P raw rank s) (p : Env.Finite P b)
    (d k v : M) (hi : lt d H) where
  post : M → Test (fieldFrame c.series (finite g p) d)
  written : Indexed post k
  protectedAt : ∀ {i j}, lt i k → Pending i j → Keeps (post i) j
  skip : ∀ {i w}, (∀ x, i ≠ pair (num 5) x) → post i w
  run : ∀ {i n} {B : Test (fieldFrame c.series (finite g p) d)}
      {w z : Site c.series (finite g p) d}, lt i k →
    (∃ x, i = pair (num 5) x) → Keeps B i →
    Pinned.Step (add (num 4) n) w z → B w → HasCuts w i →
    kept (tests c.series (Env.slots (finite g p) d) v hi) i w.point →
    ∃ y u, Pinned.Step n y u ∧ B y ∧ post i y
  finish : ∀ {n u} {w o y last : Site c.series (finite g p) d},
    Scored c g p v hi k n u w.point o.point last.point →
    Pinned.Step (num 3) o y → SlotAt o (num 1) bottom →
    (slots g p).ok h bottom → HasCuts o k → (∀ i, lt i k → post i o) →
    ∀ z, Key z → SegmentAt k (bit u) z

end LTF.TOPJOIN
