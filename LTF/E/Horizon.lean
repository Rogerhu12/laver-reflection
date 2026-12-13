import LTF.E.Bridge
import LTF.E.Guard

/-! The same finite segment suffices for both clashes. Queries are made
at U. Formula signs refer to the current synchronized image in T 0. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e g n j : Nat} {B U F V : Col} {T Z : Nat → Col}
    {D X : Type} {d : Source D} {x y : X}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop} {A : Two (M.prod (L.prod L)) r}

structure Horizon (M : Slots s (B H+1) D) (b g : Nat) (d : Source D)
    (U : Col) (T : Nat → Col) (F V : Col) (Z : Nat → Col) : Prop where
  part : Window M b (distance g) d U T F V
  last : Edge s H V (Z 0)
  tail : Run s H B (g+2) Z

namespace Horizon
variable (h : Horizon M b g d U T F V Z)
include h

theorem span : Edge s H U (Z (g+2)) :=
  ((h.part.step.trans h.part.late).trans h.last).trans
    (Edge.along h.tail.edges (Nat.zero_lt_succ _) (Nat.le_refl _))

theorem map (hj : Row s (B H+1) j) (hz : act s j (Z (g+2) H) < s) :
    Horizon M b g (d.shift M j) (image s j U) (fun i => image s j (T i))
      (image s j F) (image s j V) (fun i => image s j (Z i)) :=
  let f := h.tail.bound hz (Nat.zero_le _) (Nat.le_refl _)
  ⟨h.part.map hj (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (h.last.before (Nat.le_refl _) (Nat.le_refl _)))) f),h.last.map f,h.tail.map hj hz⟩

theorem initial (i : Inputs L low cut d U x y) :
    let P := M.prod (L.prod L)
    let u : Point H B P := ⟨T 0,argsAt M L d x y (T 0 0),
      h.part.usable.trans h.part.step,h.part.valid i⟩
    ∃ w, Point.Step 1 u w ∧ w.col = Z 0 ∧ w.arg = P.push 0 (Z 0 0) u.arg := by
  let C : Nat → Col := fun k => if k = 0 then T 0 else Z 0
  have q : Run s H B 1 C := by
    refine ⟨h.part.usable.trans h.part.step,?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k; exact h.part.late.trans h.last
  exact ⟨_,Point.first_last q (h.part.valid i),rfl,rfl⟩

theorem conflicts (c : Guards M L b r e g elig low cut pre A)
    (ep : elig d.p d.O) (i : Inputs L low cut d U x y) :
    (Read M L b (distance g) A.pos d x y U →
      Read M L b (distance g) A.neg d x y U → False) ∧
    (Refuse M L b (distance g) A.pos d x y U →
      Refuse M L b (distance g) A.neg d x y U → False) := by
  have a := h.part
  have hr := Nat.lt_of_le_of_lt c.rb c.bh
  have rH := Nat.lt_trans (Nat.lt_succ_self _) hr
  obtain ⟨w,step,col,arg⟩ := h.initial i
  have ctx := c.context.stable step (c.start a i ep)
  have val : (M.prod (L.prod L)).ok (Z 0 0) w.arg := by rw [← col]; exact w.valid
  have run : Point.Step (g+2) w (Point.finish h.tail val) := ⟨_,h.tail,col.symm,rfl,rfl⟩
  have arg' : w.arg = (M.prod (L.prod L)).push 0 (Z 0 0) (argsAt M L d x y (T 0 0)) := arg
  constructor
  · intro p q
    have pos := a.fromRead h.last i c.ord c.refl c.inputs c.old c.eb ep A.hp c.rb c.walk.1 p
    have neg := a.fromRead h.last i c.ord c.refl c.inputs c.old c.eb ep A.hn c.rb c.walk.2 q
    apply A.doubleClash hr c.dual run
    refine ⟨ctx,?_⟩
    unfold Signs.Test.both Test.interp
    dsimp only
    rw [col,arg']
    exact ⟨pos,neg⟩
  · intro p q
    have pos := a.fromRefusal h.last i c.ord c.inputs A.hp rH c.mp p
    have neg := a.fromRefusal h.last i c.ord c.inputs A.hn rH c.mn q
    apply Signs.Closes.weaken (n := g) (m := g+2)
      (A := c.context.both ((A.pair rH).kp.both (A.pair rH).kn)) c.dual.inverse (by omega) run
    refine ⟨ctx,?_⟩
    unfold Signs.Test.both Two.pair Test.interp
    dsimp only
    rw [col,arg']
    exact ⟨pos,neg⟩

/-- Any action on the long segment permits a completely fresh pair at
the new initial time. No lifts of x or y through j are quantified here. -/
theorem fresh (c : Guards M L b r e g elig low cut pre A)
    (ep : elig d.p d.O) (hj : Row s (B H+1) j) (hz : act s j (Z (g+2) H) < s)
    (i : Inputs L low cut (d.shift M j) (image s j U) x y) :
    let read := fun G => Read M L b (distance g) G (d.shift M j) x y (image s j U)
    let no := fun G => Refuse M L b (distance g) G (d.shift M j) x y (image s j U)
    (read A.pos → read A.neg → False) ∧ (no A.pos → no A.neg → False) := by
  have f := h.map hj hz
  exact f.conflicts c (c.old.move (h.part.source.left.cut c.eb) h.part.source.param
    hj (f.part.source.left.lt c.eb) ep) i

/-- Read a single sign against an independently given incompatible test.
The extra predicate E can express full input eligibility. -/
theorem query {q : Nat} {J : D × X × X → Col → Prop}
    (c : Guards M L b r e g elig low cut pre A)
    (ep : elig d.p d.O) (i : Inputs L low cut d U x y)
    (E : Signs.Test (Point.frame H B (M.prod (L.prod L))))
    (jj : Test (M.prod (L.prod L)) q J) (hq : q ≤ H) (hn : n+1 ≤ g+2)
    (cl : Signs.Closes n ((c.context.both E).both
      ((A.hp.interp (Nat.le_trans (Nat.le_succ r) (Nat.le_trans c.rb (Nat.le_of_lt c.bh)))).both
        (jj.interp hq))))
    (ev : E ⟨T 0,argsAt M L d x y (T 0 0),h.part.usable.trans h.part.step,h.part.valid i⟩)
    (read : Read M L b (distance g) A.pos d x y U)
    (opp : J (argsAt M L d x y (T 0 0)) (T 0)) : False := by
  have a := h.part
  have hr := Nat.lt_of_le_of_lt c.rb c.bh
  have pos := a.fromRead h.last i c.ord c.refl c.inputs c.old c.eb ep A.hp c.rb c.walk.1 read
  obtain ⟨w,step,col,arg⟩ := h.initial i
  have val : (M.prod (L.prod L)).ok (Z 0 0) w.arg := by rw [← col]; exact w.valid
  have run : Point.Step (g+2) w (Point.finish h.tail val) := ⟨_,h.tail,col.symm,rfl,rfl⟩
  apply Signs.Closes.weaken (n := n+1) (m := g+2) (A :=
    (c.context.both E).both ((A.hp.rejection_test.rejection_test.interp hr).both
      (jj.interp hq))) (A.hp.doubleCross (Γ := c.context.both E) (K := jj.interp hq) (n := n) hr cl) hn run
  refine ⟨⟨c.context.stable step (c.start a i ep),E.stable step ev⟩,?_,
    (jj.interp hq).stable step opp⟩
  unfold Test.interp
  dsimp only
  rw [col,arg]; exact pos

end Horizon

def Guards.flip (c : Guards M L b r e g elig low cut pre A) :
    Guards M L b r e g elig low cut pre A.flip :=
  ⟨c.rb,c.bh,c.eb,c.old,c.inputs,c.ord,c.refl,c.mn,c.mp,c.context,c.dual.flip,c.qualified⟩

end LTF.E
