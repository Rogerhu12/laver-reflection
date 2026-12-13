import LTF.E.Reverse
import LTF.E.Forward
import LTF.E.Project

/-! The cost of a comparison path on an actual finite chain. -/

namespace LTF.E
open Laver Laver.Columns

variable {s H r g n m : Nat} {B : Col} {Z : Nat → Col}
    {X D : Type} {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {pre : Nat → X → X → Prop} {cut : X → Nat}
    {low : X → Col → Prop} {elig : D → Col → Prop}
    {a b : X × X} {p : D}

private def ordered (pre : Nat → X → X → Prop) (t : Nat) (a b : X × X) : Prop :=
  pre t a.1 b.1 ∧ pre t a.2 b.2

/-- An oriented comparison is stable at any positive prefix rank. -/
private theorem orderedTest (M : Slots s (B H+1) D) (o : SlotOrder L cut pre) (r : Nat) :
    Test (M.prod ((L.prod L).prod (L.prod L))) (r+1)
      (fun x T => ordered pre (T 0) x.2.1 x.2.2) := by
  constructor
  · intro T x j ht hx hj hjs h
    have h₀ := (ht.map hjs).lt (Nat.zero_le _)
    exact ⟨o.mono hx.2.1.1 hx.2.2.1 h.1 hj (Nat.le_refl _) h₀,
      o.mono hx.2.1.2 hx.2.2.2 h.2 hj (Nat.le_refl _) h₀⟩
  · intro S T x _ _ hx eq _ h
    rw [← eq 0 (Nat.zero_lt_succ _), (M.prod ((L.prod L).prod (L.prod L))).unit hx]
    exact h

/-- The intermediate point is the end of this very prefix, so an
inductive rejection can be used at exactly the same column. -/
private theorem trailingStep {Y : Type} {P : Slots s (B H+1) Y} {x : Y}
    (u : Run s H B (n+m) Z) (hx : P.ok (Z 0 0) x) :
    Point.Step m (Point.finish (u.take (Nat.le_add_right n m)) hx) (Point.finish u hx) := by
  have a := u.take (Nat.le_add_right n m)
  have v := u.drop
  have ht : Z n 0 < s := v.first.dst.lt (Nat.zero_le _)
  have hs := (u.atPos (Nat.le_refl _)).dst.lt (Nat.zero_le _)
  have hh := (frontOf u.first).base
  exact ⟨_,v,rfl,rfl,(P.afterExt hx hh a.time ht (Row.id hh)
    (show act s 0 (Z n 0) ≤ Z (n+m) 0 by rw [act_zero (Nat.le_of_lt ht)]; exact v.time)
    hs).symm⟩

variable {Γ : Signs.Test (Point.frame H B (M.prod (L.prod L)))}
    {A : Two (M.prod (L.prod L)) r} {hr : r < H}

private def KAt (L : Slots s (B H+1) X) (M : Slots s (B H+1) D)
    (A : Two (M.prod (L.prod L)) r) (Z : Nat → Col) (p : D) (a : X × X)
    (n : Nat) : Prop :=
  rejection (M.prod (L.prod L)) r A.pos
    ((M.prod (L.prod L)).push 0 (Z n 0) (p,a)) (Z n)

/-- Use the extra coordinates of a shared tuple to track a whole adjacent
comparison. The earlier segment of length n may already have been spent
transferring the rejection along a different part of the path. -/
private theorem liftCompare (o : SlotOrder L cut pre)
    (mp : InputMono M L r pre A.pos) (mn : InputMono M L r pre A.neg)
    (dual : Signs.Dual Γ (A.pair hr) g)
    (qualify : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → Γ w)
    (u : Run s H B (n+(2*g+2)) Z) (hp : M.ok (Z 0 0) p) (ep : elig p (Z 0))
    (ha : Ready L low (Z 0) a) (hb : Ready L low (Z 0) b) (h : ordered pre (Z 0 0) a b) :
    (KAt L M A Z p a n → KAt L M A Z p b (n+(2*g+2))) ∧
    (KAt L M A Z p b n → KAt L M A Z p a (n+(2*g+2))) := by
  let cmp := orderedTest M o r
  let guard := (leftΓ Γ).both ((rightΓ Γ).both (cmp.interp hr))
  have la := (leftDual dual).restrict (Q := guard) (fun x => x.1)
  have rb := (rightDual dual).restrict (Q := guard) (fun x => x.2.1)
  have impl := Two.anti (leftTwo A) (rightTwo A) hr cmp
    (fun f v e t => mp (f.cut (Nat.le_succ _)) v.1 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2
      e.1 e.2 t)
    (fun f v e t => mn (f.cut (Nat.le_succ _)) v.1 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2
      e.1 e.2 t)
  have anti : Signs.Anti guard ((leftTwo A).pair hr) ((rightTwo A).pair hr) :=
    ⟨fun t => impl.pos t.2.2, fun t => impl.neg t.2.2⟩
  have hx : (M.prod ((L.prod L).prod (L.prod L))).ok (Z 0 0) (p,a,b) :=
    ⟨hp,ha.1,hb.1⟩
  have now : guard ⟨Z 0,(p,a,b),u.first,hx⟩ :=
    ⟨qualify (w := leftPoint ⟨Z 0,(p,a,b),u.first,hx⟩) ep ha.2.1 ha.2.2,
      qualify (w := rightPoint ⟨Z 0,(p,a,b),u.first,hx⟩) ep hb.2.1 hb.2.2,h⟩
  have mid := guard.stable (Point.first_last (u.take (Nat.le_add_right n (2*g+2))) hx) now
  have tail := trailingStep u hx
  have rev := (anti.reverse la rb tail mid).1
  exact ⟨rev, fun k => ((leftTwo A).pair hr).kp.stable tail (anti.pos mid k)⟩

private theorem transferAlong (o : SlotOrder L cut pre)
    (mp : InputMono M L r pre A.pos) (mn : InputMono M L r pre A.neg)
    (dual : Signs.Dual Γ (A.pair hr) g)
    (qualify : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → Γ w)
    (hp : M.ok (Z 0 0) p) (ep : elig p (Z 0))
    (w : Walk L low pre (Z 0) n a b) (u : Run s H B (n*(2*g+2)) Z)
    (k : rejection (M.prod (L.prod L)) r A.pos (p,b) (Z 0)) :
    KAt L M A Z p a (n*(2*g+2)) := by
  induction w with
  | @nil a h =>
    have hv : (M.prod (L.prod L)).ok (Z 0 0) (p,a) := ⟨hp,h.1⟩
    unfold KAt
    rwa [Nat.zero_mul, (M.prod (L.prod L)).unit hv]
  | @cons a b c n ha edge w ih =>
    rw [Nat.succ_mul] at u ⊢
    have moved := ih (u.take (Nat.le_add_right _ _)) k
    rcases edge with ab | ba
    · exact (liftCompare o mp mn dual qualify u hp ep ha w.first ab).2 moved
    · exact (liftCompare o mp mn dual qualify u hp ep w.first ha ba).1 moved

private theorem closePos (o : SlotOrder L cut pre)
    (mp : InputMono M L r pre A.pos) (mn : InputMono M L r pre A.neg)
    (dual : Signs.Dual Γ (A.pair hr) g)
    (qualify : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → Γ w) :
    WalkCloses M L (8*(2*g+2)) elig low pre A.pos (rejection (M.prod (L.prod L)) r A.pos) := by
  intro Z p a b u hp ep w h k
  have reject := transferAlong o mp mn dual qualify hp ep w u k
  have hv : (M.prod (L.prod L)).ok (Z 0 0) (p,a) := ⟨hp,w.first.1⟩
  have later := (A.pair hr).pos.stable (Point.first_last u hv) h
  exact (A.pair hr).rp.clash (w := Point.finish u hv) later reject

/-- The two rejections move in either direction along the concrete
eight-step path. The inputs of each step need only low qualification.
Complementarity is used solely for one evaluation at a time. -/
theorem Two.walkCloses (A : Two (M.prod (L.prod L)) r) (hr : r < H)
    (o : SlotOrder L cut pre)
    (mp : InputMono M L r pre A.pos) (mn : InputMono M L r pre A.neg)
    (dual : Signs.Dual Γ (A.pair hr) g)
    (qualify : ∀ {w}, elig w.arg.1 w.col → low w.arg.2.1 w.col → low w.arg.2.2 w.col → Γ w) :
    WalkCloses M L (8*(2*g+2)) elig low pre A.pos (rejection (M.prod (L.prod L)) r A.pos) ∧
    WalkCloses M L (8*(2*g+2)) elig low pre A.neg (rejection (M.prod (L.prod L)) r A.neg) :=
  ⟨closePos o mp mn dual qualify,
   closePos (A := A.flip) (hr := hr) o mn mp dual.flip qualify⟩

end LTF.E
