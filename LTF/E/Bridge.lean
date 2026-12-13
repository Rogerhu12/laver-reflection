import LTF.E.Window
import LTF.E.ReadEdge
import LTF.E.WalkClosure

/-! Applying compression to both sides of the comparison. A reading
forces double rejection of its guard. A refused reading forces single
rejection. All three input values in the conclusions are those of the
current synchronized step, extended to the end. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e N j g : Nat} {B U F V Z : Col} {T : Nat → Col}
    {D X : Type} {d : Source D} {x y : X}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop} {G : D × X × X → Col → Prop}

namespace Window
variable (a : Window M b N d U T F V)
include a

theorem gap₀ : d.PO b < U 0 := a.gap.before (Nat.le_of_lt a.height) (Nat.zero_le _)

theorem fromRead (last : Edge s H V Z) (i : Inputs L low cut d U x y)
    (o : SlotOrder L cut pre) (refl : ∀ {t z}, L.ok t z → pre t z z)
    (lt : Test L 1 low) (et : Test M e elig) (he : e ≤ b) (ep : elig d.p d.O)
    (test : Test (M.prod (L.prod L)) r G) (hr : r+1 ≤ b)
    (close : WalkCloses M L N elig low pre G (rejection (M.prod (L.prod L)) r G))
    (p : Read M L b N G d x y U) :
    let P := M.prod (L.prod L)
    rejection P (r+1) (rejection P r G)
      (P.push 0 (Z 0) (argsAt M L d x y (T 0 0))) Z := by
  have h := a.height
  have hs := a.size
  apply a.pull test.rejection_test (by omega) last (a.valid i)
  intro j hj hv z
  rw [a.args_map i hj hv] at z
  have f := a.map hj hv
  have u := a.inputs_map i o lt hj hv
  have yj := read_move test (by omega) a.source ((frontOf a.usable).cut (by omega))
    i.xOk i.yOk hj (f.step.src.lt (by omega)) p
  have rt := read_edge f.source (by omega) f.step f.gap₀ test (by omega) u.xOk u.yOk yj
  have ej := et.move (a.source.left.cut he) a.source.param hj (f.source.left.lt he) ep
  exact read_conflict_at f.source f.size f.height f.old f.gap f.step f.sync o refl
    lt et he test (by omega) test.rejection_test hr close u.xOk u.yOk u.cx u.cy u.px
    u.lx u.ly ej rt z

theorem fromRefusal (last : Edge s H V Z) (i : Inputs L low cut d U x y)
    (o : SlotOrder L cut pre) (lt : Test L 1 low)
    (test : Test (M.prod (L.prod L)) r G) (hr : r < H) (mono : InputMono M L r pre G)
    (p : Refuse M L b N G d x y U) :
    let P := M.prod (L.prod L)
    rejection P r G (P.push 0 (Z 0) (argsAt M L d x y (T 0 0))) Z := by
  have h := a.height
  have hs := a.size
  apply a.pull test hr last (a.valid i)
  intro j hj hv z
  rw [a.args_map i hj hv] at z
  have f := a.map hj hv
  have u := a.inputs_map i o lt hj hv
  have yj := refuse_move a.source ((frontOf a.usable).cut (by omega)) a.gap₀
    i.xOk i.yOk hj (f.step.src.lt (by omega)) p
  have rt := refuse_edge f.source (by omega) f.step f.gap₀ u.xOk u.yOk yj
  exact forward_clash f.source f.size f.height (Nat.le_of_lt hr) f.base f.old f.gap f.step
    f.edges f.finish f.next (f.sync _ (Nat.zero_le _)) o test mono u.xOk u.yOk
    (Nat.le_trans u.cx (Nat.le_of_lt f.source.cut))
    (Nat.le_trans u.cy (Nat.le_of_lt f.source.cut)) z rt

/-- All old and new parameters are qualified at the required ranks.
In particular x after P is checked using synchronization on just 0,1. -/
theorem current (i : Inputs L low cut d U x y)
    (lt : Test L 1 low) (et : Test M e elig) (he : e ≤ H) (ep : elig d.p d.O) :
    let z := argsAt M L d x y (T 0 0)
    elig z.1 (T 0) ∧ low z.2.1 (T 0) ∧ low z.2.2 (T 0) := by
  have ho := (a.old.trans a.gap).trans a.step
  have hp := et.edge he ho a.source.left.start a.source.param ep
  have hh : 1 ≤ H := Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_trans a.size (Nat.le_of_lt a.height))
  have hy := lt.edge hh a.step a.usable.sep i.yOk i.ly
  have h₁ : act s d.P (U 1) < s := by rw [a.sync _ (Nat.le_refl _)]; exact a.step.dst.lt hh
  have f := (frontOf a.usable).cut hh
  have q := lt.move f i.xOk a.source.row h₁ i.lx
  have hv := L.valid i.xOk a.source.row (Nat.le_refl _) ((f.map h₁).lt (Nat.zero_le _))
  have z := lt.congr (f.map h₁) ((frontOf (a.usable.trans a.step)).cut hh) hv a.sync q
  change low (L.push d.P (act s d.P (U 0)) x) (T 0) at z
  rw [a.sync 0 (Nat.zero_le _)] at z
  exact ⟨hp,z,hy⟩

end Window

/-- Formula-side data only. No record, reading or desired behavioral
equivalence is among the hypotheses. -/
structure Guards (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (b r e g : Nat) (elig : D → Col → Prop) (low : X → Col → Prop)
    (cut : X → Nat) (pre : Nat → X → X → Prop) (A : Two (M.prod (L.prod L)) r) where
  rb : r+1 ≤ b
  bh : b < H
  eb : e ≤ b
  old : Test M e elig
  inputs : Test L 1 low
  ord : SlotOrder L cut pre
  refl : ∀ {t z}, L.ok t z → pre t z z
  mp : InputMono M L r pre A.pos
  mn : InputMono M L r pre A.neg
  context : Signs.Test (Point.frame H B (M.prod (L.prod L)))
  dual : Signs.Dual context (A.pair (Nat.lt_of_succ_le (Nat.le_trans rb (Nat.le_of_lt bh)))) g
  qualified : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → context w

def distance (g : Nat) := 8 * (2*g + 2)

namespace Guards
variable {A : Two (M.prod (L.prod L)) r} (c : Guards M L b r e g elig low cut pre A)
include c

theorem walk :
    WalkCloses M L (distance g) elig low pre A.pos (rejection (M.prod (L.prod L)) r A.pos) ∧
    WalkCloses M L (distance g) elig low pre A.neg (rejection (M.prod (L.prod L)) r A.neg) :=
  A.walkCloses _ c.ord c.mp c.mn c.dual c.qualified

theorem start (a : Window M b (distance g) d U T F V)
    (i : Inputs L low cut d U x y) (ep : elig d.p d.O) :
    c.context ⟨T 0, argsAt M L d x y (T 0 0), a.usable.trans a.step, a.valid i⟩ := by
  obtain ⟨p,h,k⟩ := a.current i c.inputs c.old (Nat.le_trans c.eb (Nat.le_of_lt c.bh)) ep
  exact c.qualified p h k

end Guards
end LTF.E
