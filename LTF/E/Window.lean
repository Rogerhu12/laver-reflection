import LTF.E.ReaderLaws
import LTF.E.Reverse
import LTF.E.Frame

/-! Synchronized windows and compression with a prescribed old segment. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e N j : Nat} {B U F V Z : Col} {T : Nat → Col}
    {D X : Type} {d : Source D} {x y : X} {p : D}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop}

/-- No assumption about the inputs, the guard or its value occurs here. -/
structure Window (M : Slots s (B H+1) D) (b N : Nat) (d : Source D)
    (U : Col) (T : Nat → Col) (F V : Col) : Prop where
  source : Source.Valid M b d
  size : 2 ≤ b
  height : b < H
  base : Edge s H B d.O
  old : Edge s H d.O d.PO
  gap : Edge s H d.PO U
  step : Edge s H U (T 0)
  edges : ∀ i, i < N → Edge s H (T i) (T (i+1))
  finish : Edge s H (T N) F
  next : Edge s H F V
  sync : ∀ i, i ≤ 1 → act s d.P (U i) = T 0 i

structure Inputs (L : Slots s (B H+1) X) (low : X → Col → Prop)
    (cut : X → Nat) (d : Source D) (U : Col) (x y : X) : Prop where
  xOk : L.ok (U 0) x
  yOk : L.ok (U 0) y
  lx : low x U
  ly : low y U
  cx : cut x < d.c
  cy : cut y < d.c
  px : act s d.P (cut x) < d.c

def argsAt (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (d : Source D) (x y : X) (t : Nat) : D × X × X :=
  (M.push 0 t d.p, L.push d.P t x, L.push 0 t y)

namespace Window

variable (a : Window M b N d U T F V)
include a

theorem late : Edge s H (T 0) V := by
  have f := a.finish.trans a.next
  by_cases h : N = 0
  · subst N; exact f
  exact (Edge.along a.edges (show 0 < N by omega) (Nat.le_refl _)).trans f

theorem usable : Edge s H B U := (a.base.trans a.old).trans a.gap

theorem small (hj : act s j (V H) < s) : act s j (T 0 H) < s :=
  Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (a.late.before
    (Nat.le_refl _) (Nat.le_refl _)))) hj

theorem map (hj : Row s (B H+1) j) (hv : act s j (V H) < s) :
    Window M b N (d.shift M j) (image s j U) (fun i => image s j (T i))
      (image s j F) (image s j V) := by
  have prev {A C : Col} (u : Edge s H A C) (t : act s j (C H) < s) : act s j (A H) < s :=
    Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
      (u.before (Nat.le_refl _) (Nat.le_refl _)))) t
  have hf := prev a.next hv
  have ht := a.small hv
  have hu := prev a.step ht
  have hp := prev a.gap hu
  have run : Run s H B N T := ⟨a.usable.trans a.step, a.edges⟩
  refine ⟨a.source.map hj ((a.old.dst.map hp).lt (Nat.le_of_lt a.height)), a.size,
    a.height, mapBase a.base hj (prev a.old hp), a.old.map hp, a.gap.map hu,
    a.step.map ht, (run.map hj (prev a.finish hf)).edges, a.finish.map hf, a.next.map hv, ?_⟩
  intro i hi; simp only [Source.shift,image,act_intertwine,a.sync i hi]

theorem inputs_map (i : Inputs L low cut d U x y) (o : SlotOrder L cut pre)
    (lt : Test L 1 low) (hj : Row s (B H+1) j) (hv : act s j (V H) < s) :
    Inputs L low cut (d.shift M j) (image s j U)
      (L.push j (act s j (U 0)) x) (L.push j (act s j (U 0)) y) := by
  have hs := a.size
  have hb := a.height
  have u := (a.map hj hv).step.src
  have t : act s j (U 0) < s := u.lt (Nat.zero_le _)
  have f := (frontOf a.usable).cut (by omega : 1 ≤ H)
  have ct : act s j d.c < s :=
    Nat.lt_trans (a.map hj hv).source.cut ((a.map hj hv).source.left.lt (Nat.zero_le _))
  have below {x : Nat} (hc : x < d.c) : act s j x < (d.shift M j).c :=
    act_strict (Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt hc)) ct) hc
  refine ⟨L.valid i.xOk hj (Nat.le_refl _) t,L.valid i.yOk hj (Nat.le_refl _) t,
    lt.move f i.xOk hj (u.lt (by omega)) i.lx,lt.move f i.yOk hj (u.lt (by omega)) i.ly,
    ?_,?_,?_⟩
  · rw [o.cutMove i.xOk hj (Nat.le_refl _) t]; exact below i.cx
  · rw [o.cutMove i.yOk hj (Nat.le_refl _) t]; exact below i.cy
  · simp only [o.cutMove i.xOk hj (Nat.le_refl _) t, Source.shift, act_intertwine]
    exact below i.px

theorem valid (i : Inputs L low cut d U x y) :
    (M.prod (L.prod L)).ok (T 0 0) (argsAt M L d x y (T 0 0)) :=
  let hh := a.source.left.base
  let ht := a.step.dst.lt (Nat.zero_le _)
  ⟨M.extOk a.source.param hh (Nat.le_of_lt (((a.old.trans a.gap).trans a.step).before
      (Nat.zero_le _) (Nat.zero_le _))) ht,
    L.valid i.xOk a.source.row (Nat.le_of_eq (a.sync 0 (Nat.zero_le _))) ht,
    L.extOk i.yOk hh (Nat.le_of_lt (a.step.before (Nat.zero_le _) (Nat.zero_le _))) ht⟩

theorem args_map (i : Inputs L low cut d U x y) (hj : Row s (B H+1) j)
    (hv : act s j (V H) < s) :
    (M.prod (L.prod L)).push j (act s j (T 0 0)) (argsAt M L d x y (T 0 0)) =
    argsAt M L (d.shift M j) (L.push j (act s j (U 0)) x)
      (L.push j (act s j (U 0)) y) (act s j (T 0 0)) := by
  have f := a.map hj hv
  have hh := a.source.left.base
  have ht := a.step.dst.lt (Nat.zero_le _)
  have t : act s j (T 0 0) < s := f.step.dst.lt (Nat.zero_le _)
  have ut := Nat.le_of_lt (a.step.before (Nat.zero_le _) (Nat.zero_le _))
  have ot := Nat.le_of_lt (((a.old.trans a.gap).trans a.step).before
    (Nat.zero_le _) (Nat.zero_le _))
  have u := Nat.lt_of_le_of_lt (act_mono ut) t
  have z := Nat.lt_of_le_of_lt (act_mono ot) t
  have xx := L.intertwine i.xOk hh hj a.source.row (Nat.le_refl _) u
    (Nat.le_of_eq (a.sync 0 (Nat.zero_le _))) ht (Nat.le_of_eq (f.sync 0 (Nat.zero_le _)))
    (Nat.le_refl _) t
  unfold image at xx
  simp only [argsAt, Slots.prod, Source.shift, M.afterExt a.source.param hh ot ht hj
    (Nat.le_refl _) t, L.afterExt i.yOk hh ut ht hj (Nat.le_refl _) t,
    M.extend a.source.param hh hj (Nat.le_refl _) z (act_mono ot) t,
    L.extend i.yOk hh hj (Nat.le_refl _) u (act_mono ut) t, xx]

/-- Every test at the end, after an additional row, pulls back to a
simultaneously transformed window. The body can include rejection. -/
theorem pull {Y : Type} {P : Slots s (B H+1) Y} {a₀ : Y} {A : Y → Col → Prop} (hA : Test P r A) (hr : r < H)
    (endEdge : Edge s H V Z) (hp : P.ok (T 0 0) a₀)
    (cl : ∀ j, Row s (B H+1) j → act s j (V H) < s →
      A (P.push j (act s j (T 0 0)) a₀) (image s j (T 0)) → False) :
    rejection P r A (P.push 0 (Z 0) a₀) Z := by
  intro j hj ht _ _
  let C : Nat → Col := fun i => if i = 0 then T 0 else if i = 1 then V else Z
  have run : Run s H B 2 C := by
    refine ⟨a.usable.trans a.step, ?_⟩
    intro i hi
    have q : i = 0 ∨ i = 1 := by omega
    rcases q with rfl | rfl
    · exact a.late
    · exact endEdge
  obtain ⟨k,hk,hv,he,ep⟩ := compress (m := 1) run hr hp hj ht
  intro ha
  apply cl k hk hv
  have hz := ((frontOf (((a.usable.trans a.step).trans a.late).trans endEdge)).cut hr).map ht
  have f := (frontOf ((a.map hk hv).usable.trans (a.map hk hv).step)).cut (Nat.le_of_lt hr)
  change P.push k (act s k (T 0 0)) a₀ = P.push j (act s j (Z 0)) (P.push 0 (Z 0) a₀) at ep
  rw [ep]
  have hpk := P.valid hp hk (Nat.le_refl _) (f.lt (Nat.zero_le _))
  rw [ep] at hpk
  have eq : act s k (T 0 0) = act s j (Z 0) := he 0 (Nat.zero_le _)
  have hzv : P.ok (image s j Z 0) (P.push j (act s j (Z 0)) (P.push 0 (Z 0) a₀)) := by
    change P.ok (act s j (Z 0)) _
    change P.ok (act s k (T 0 0)) _ at hpk
    rw [eq] at hpk; exact hpk
  exact hA.congr (hz.cut (Nat.le_succ _)) f hzv (fun i hi => (he i hi).symm) ha

end Window
end LTF.E
