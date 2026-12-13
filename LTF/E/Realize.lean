import LTF.E.Window
import LTF.E.Guard

/-! Positive information from an actual formula evaluation yields a read
at the end of the comparison, in addition to the conflicts of rejections. -/

namespace LTF.E
open Laver Laver.Columns

variable {s H r b N : Nat} {B U F V S : Col} {T : Nat → Col} {X D Y : Type}
    {d : Source D} {x y : X} {z : Y} {P : Slots s (B H+1) Y}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {pre : Nat → X → X → Prop} {cut : X → Nat} {low : X → Col → Prop}
    {G : D × X × X → Col → Prop}

theorem Test.notReject {A : Y → Col → Prop} (a : Test P r A)
    (f : Front s (B H+1) (r+1) S) (hz : P.ok (S 0) z) (ha : A z S)
    (k : rejection P r A z S) : False :=
  instance_clash (a.ignoreInput (Slots.singleton _ _)) f hz
    (y := ()) trivial k ha

theorem Test.doubleIntro {A : Y → Col → Prop} (a : Test P r A)
    (f : Front s (B H+1) (r+2) S) (hz : P.ok (S 0) z) (ha : A z S) :
    rejection P (r+1) (rejection P r A) z S := by
  intro j hj h _ _ k
  have u := f.map h
  have hmv := P.valid hz hj (Nat.le_refl _) (u.lt (Nat.zero_le _))
  have hma := a.move (f.cut (by omega)) hz hj (u.lt (by omega : r ≤ r+2)) ha
  exact a.notReject (u.cut (Nat.le_succ _)) hmv hma k

/-- Direct introduction for both branches of the guarded formula. The
negative branch uses only the movement of the negative sign. -/
theorem Two.guardIntro {E : Y → Col → Prop} (a : Two P r) (e : Test P r E)
    (f : Front s (B H+1) (r+3) S) (hz : P.ok (S 0) z) (he : E z S) :
    (a.pos z S → (a.guard e).pos z S) ∧ (a.neg z S → (a.guard e).neg z S) := by
  constructor
  · exact fun h => (e.both a.hp).doubleIntro (f.cut (Nat.le_succ _)) hz ⟨he,h⟩
  · intro h j hj hs _ _ k
    have u := f.map hs
    have hmv := P.valid hz hj (Nat.le_refl _) (u.lt (Nat.zero_le _))
    have hma := a.hn.move (f.cut (by omega)) hz hj (u.lt (by omega : r ≤ r+3)) h
    exact a.hn.notReject (u.cut (by omega)) hmv hma k.2

/-- Produce the read witnessed by lQ on the transported chain, without
assuming anything about a refusal. -/
theorem forward_read (v : Source.Valid M b d)
    (hb : 2 ≤ b) (hH : b < H) (hr : r ≤ H) (base : Edge s H B d.O)
    (old : Edge s H d.O d.PO) (gap : Edge s H d.PO U) (step : Edge s H U (T 0))
    (edges : ∀ i, i < N → Edge s H (T i) (T (i+1)))
    (finish : Edge s H (T N) F) (next : Edge s H F V)
    (now : act s d.P (U 0) = T 0 0)
    (o : SlotOrder L cut pre) (test : Test (M.prod (L.prod L)) r G)
    (mono : InputMono M L r pre G)
    (hx : L.ok (U 0) x) (hy : L.ok (U 0) y) (cx : cut x < d.O 0) (cy : cut y < d.O 0)
    (g : G (M.push 0 (T 0 0) d.p, L.push d.P (T 0 0) x, L.push 0 (T 0 0) y) (T 0)) :
    Read M L b N G d (L.push 0 (V 0) x) (L.push 0 (V 0) y) V := by
  obtain ⟨q,l,a⟩ := bridgeForward (by omega) hH old gap step edges finish next
    (v.sync _ (Nat.zero_le _)) now
  have late : Edge s H (T 0) F := by
    by_cases hN : N = 0
    · subst N; exact finish
    exact (Edge.along edges (show 0 < N by omega) (Nat.le_refl _)).trans finish
  have direct := a.guard old gap step late next v.left.start v.row now hr o test mono
    v.param hx hy cx cy g
  let w := comp s l q
  have hw : Row s (B H+1) w := ⟨comp_lt _ _ _,fun i hi =>
    a.fix _ (Nat.lt_of_lt_of_le hi v.left.start)⟩
  have vis : Visit s H b N B d V w (image s w d.O) (image s w d.PO)
      (fun i => image s w (T i)) :=
    ⟨hw,fun i hi => a.fix _ (Nat.lt_trans hi v.cut), mapBase base hw a.old.src.top,
      a.old,a.skip,a.edges,a.last,fun _ _ => rfl,fun _ _ => rfl,fun i hi => a.head _ hi⟩
  refine ⟨_,_,_,_,vis,?_⟩
  have uv := Nat.le_of_lt (((step.trans late).trans next).before (Nat.zero_le _) (Nat.zero_le _))
  have vs := next.dst.lt (Nat.zero_le _)
  rw [L.extend hy v.left.base (Row.id v.left.base)
    (by rw [act_zero (by omega : U 0 ≤ s)]; exact uv) vs
    (Nat.le_of_lt vis.gap) (vis.skip.dst.lt (Nat.zero_le _))]
  exact direct

/-- A common window and the same old data realize both possible answers
to a new query. This does not require a decision procedure for the signs. -/
theorem Window.realize {E : D × X × X → Col → Prop}
    (w : Window M b N d U T F V) (i : Inputs L low cut d U x y)
    (o : SlotOrder L cut pre) (a : Two (M.prod (L.prod L)) r)
    (e : Test (M.prod (L.prod L)) r E) (hr : r+3 ≤ H)
    (mp : InputMono M L (r+3) pre (a.guard e).pos)
    (mn : InputMono M L (r+3) pre (a.guard e).neg)
    (he : E (argsAt M L d x y (T 0 0)) (T 0)) :
    let z := argsAt M L d x y (T 0 0)
    let read := fun G => Read M L b N G d (L.push 0 (V 0) x) (L.push 0 (V 0) y) V
    (a.pos z (T 0) → read (a.guard e).pos) ∧
    (a.neg z (T 0) → read (a.guard e).neg) := by
  have f := (frontOf (w.usable.trans w.step)).cut hr
  have pair := a.guardIntro e f (w.valid i) he
  have cx := Nat.lt_trans i.cx w.source.cut
  have cy := Nat.lt_trans i.cy w.source.cut
  have now := w.sync 0 (Nat.zero_le _)
  exact ⟨fun p => forward_read w.source w.size w.height hr w.base w.old w.gap w.step w.edges
    w.finish w.next now o (a.guard e).hp mp i.xOk i.yOk cx cy (pair.1 p),
    fun n => forward_read w.source w.size w.height hr w.base w.old w.gap w.step w.edges
    w.finish w.next now o (a.guard e).hn mn i.xOk i.yOk cx cy (pair.2 n)⟩

end LTF.E
