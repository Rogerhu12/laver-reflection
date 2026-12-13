import LTF.E.Graph

/-! Simultaneous comparisons for partial formula signs, including the
nontrivial rank-six cell gate on the two current inputs. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e n len P m : Nat} {B U V F : Col} {T Z : Nat → Col}
    {D X : Type} {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop} {cell : X → Cell} {p : D}
    {A : Two (M.prod (L.prod L)) r}
    {d : Cell} {a : Fin 6 → Nat}

theorem Cell.Projection.test (pr : Cell.Projection L cell) :
    Test L 6 (fun x T => (cell x).eligible s T) := by
  constructor
  · intro T x j f ok row sm h
    have ht := (f.map sm).lt (Nat.zero_le _)
    rw [pr.push ok row (Nat.le_refl _) ht]
    exact Cell.eligible_test.move f ⟨f.lt (Nat.zero_le _),pr.valid ok⟩ row sm h
  · intro S T x f g ok eq le h
    rw [← eq 0 (by decide),L.unit ok]
    have ok' : (Cell.slots s (B H+1)).ok (S 0) (cell x) :=
      ⟨f.lt (Nat.zero_le _),pr.valid ok⟩
    have a := Cell.eligible_test.raise f g ok' eq le h
    rwa [← eq 0 (by decide),(Cell.slots _ _).unit ok'] at a

def cellGate (s : Nat) (cell : X → Cell) (v : D × X × X) (T : Col) :=
  (cell v.2.1).eligible s T ∧ (cell v.2.2).eligible s T

theorem gateTest (pr : Cell.Projection L cell) (hr : 6 ≤ r) :
    Test (M.prod (L.prod L)) r (cellGate s cell) := by
  apply Test.weaken _ hr
  constructor
  · intro T v j f ok row sm h
    exact ⟨pr.test.move f ok.2.1 row sm h.1,pr.test.move f ok.2.2 row sm h.2⟩
  · intro S T v f g ok eq le h
    exact ⟨pr.test.raise f g ok.2.1 eq le h.1,pr.test.raise f g ok.2.2 eq le h.2⟩

def guardCost (n : Nat) := 2 * Signs.cost n + 6

/-- The requirements on a formula, its variables and its evaluation
tree. The tests need not decide their sign on any particular trial. -/
structure Formula (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (b e n : Nat) (elig : D → Col → Prop) (low : X → Col → Prop)
    (pre : Nat → X → X → Prop) (cell : X → Cell) (A : Two (M.prod (L.prod L)) r) where
  rank : 6 ≤ r
  bound : r+4 ≤ b
  height : b < H
  oldRank : e ≤ b
  old : Test M e elig
  inputs : Test L 1 low
  proj : Cell.Projection L cell
  order : SlotOrder L (fun x => (cell x).top) pre
  refl : ∀ {t x}, L.ok t x → pre t x x
  same : ∀ {t x y}, L.ok t x → L.ok t y → pre t x y → cell x = cell y
  pos : InputMono M L r pre A.pos
  neg : InputMono M L r pre A.neg
  context : Signs.Test (Point.frame H B (M.prod (L.prod L)))
  qualified : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → context w
  eval : Signs.Evaluation (context.both ((gateTest proj rank).interp (by omega)))
    (A.pair (by omega)) n

namespace Formula

variable (f : Formula M L b e n elig low pre cell A)

theorem gate (f : Formula M L b e n elig low pre cell A) :
    Test (M.prod (L.prod L)) r (cellGate s cell) := gateTest f.proj f.rank

def rules (f : Formula M L b e n elig low pre cell A) :
    Guards M L b (r+3) e (guardCost n) elig low (fun x => (cell x).top) pre
      (A.guard f.gate) := by
  have ht := f.height
  have hb := f.bound
  have mono := A.guardMono f.gate f.order f.pos f.neg
    (by
      intro T p x y u v _ _ hx hy hu hv i j a
      simp only [cellGate] at *
      rwa [← f.same hx hu i,← f.same hy hv j])
    (by
      intro T p x y u v _ _ hx hy hu hv i j a
      simp only [cellGate] at *
      rwa [f.same hu hx i,f.same hv hy j])
  exact ⟨hb,ht,f.oldRank,f.old,f.inputs,f.order,f.refl,mono.1,mono.2,
    f.context,A.guardDual f.gate (by omega) f.eval,f.qualified⟩

include f in
theorem gateNext {x y : X} {o : Source D} {N : Nat}
    (w : Window M b N o U T F V) (sync : image s o.P U = T 0)
    (hx : L.ok (U 0) x) (hy : L.ok (U 0) y)
    (ex : (cell x).eligible s U) (ey : (cell y).eligible s U) :
    cellGate s cell (argsAt M L o x y (T 0 0)) (T 0) := by
  have h₁ := f.rank
  have h₂ := f.bound
  have h₃ := f.height
  have hh : 6 ≤ H := by omega
  have sm : act s o.P (U 6) < s := by
    change image s o.P U 6 < s
    rw [sync]
    exact w.step.dst.lt hh
  have ex' := f.proj.test.move ((frontOf w.usable).cut hh) hx w.source.row sm ex
  rw [sync,w.sync 0 (Nat.zero_le _)] at ex'
  exact ⟨ex',f.proj.test.edge hh w.step w.usable.sep hy ey⟩

end Formula
end LTF.E
