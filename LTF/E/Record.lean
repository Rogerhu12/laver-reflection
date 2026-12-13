import LTF.E.Qualification
import LTF.E.Realize

/-! A single record for every query on the given synchronized chain.
The record's data contain neither an answer table stipulated by the
caller nor a correctness field. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H b r e g k len P : Nat} {B U F V W C : Col} {T : Nat → Col}
    {D X : Type} {d : Source D} {x y : X} {p : D}
    {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {low : X → Col → Prop} {cut : X → Nat} {pre : Nat → X → X → Prop}
    {elig : D → Col → Prop} {A : Two (M.prod (L.prod L)) r}
    {E : D × X × X → Col → Prop} {range : Source D → X → X → Prop}

def RangeExt (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (b : Nat) (range : Source D → X → X → Prop) : Prop :=
  ∀ {d t z x y}, Source.Valid M b d → d.PO b < t → t ≤ z → z < s →
    L.ok t x → L.ok t y → (range d (L.push 0 z x) (L.push 0 z y) ↔ range d x y)

structure Bounds (M : Slots s (B H+1) D) (L : Slots s (B H+1) X)
    (b : Nat) (cut : X → Nat) (range : Source D → X → X → Prop) : Prop where
  back : RangeBack M L b range
  move : RangeMove M L b range
  safe : RangeSafe M L b cut range
  extend : RangeExt M L b range

structure Binary (D : Type) where
  src : Source D
  cell : Col

def Binary.member (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b g : Nat)
    (range : Source D → X → X → Prop) (G : D × X × X → Col → Prop)
    (z : Binary D) (x y : X) (T : Col) : Prop :=
  range z.src x y ∧ Read M L b (distance g) G z.src x y T

def Binary.negative (M : Slots s (B H+1) D) (L : Slots s (B H+1) X) (b g : Nat)
    (range : Source D → X → X → Prop) (G : D × X × X → Col → Prop)
    (z : Binary D) (x y : X) (T : Col) : Prop :=
  ¬ range z.src x y ∨ Read M L b (distance g) G z.src x y T

/-- The answer is read at V on *extensions*, not on the synchronized
images of the two fresh arguments. Only the first formula argument
travels by P. The extra edge lets us use direct incompatibility at V. -/
theorem Window.answer (w : Window M b (distance g) d U T F V)
    (gate : Test (M.prod (L.prod L)) r E)
    (gr : Guards M L b (r+3) e g elig low cut pre (A.guard gate))
    (bounds : Bounds M L b cut range)
    (hH : 6 ≤ H) (fa : Front s (B H+1) 5 C) (hc : C 0 = d.c) (ha : C 5 < d.O 0)
    (qual : Full M L b g low range (A.guard gate) d C V) (after : Edge s H V W)
    (hx : L.ok (U 0) x) (hy : L.ok (U 0) y) (lx : low x U) (ly : low y U)
    (he : range d x y → E (argsAt M L d x y (T 0 0)) (T 0))
    (dec : range d x y →
      A.pos (argsAt M L d x y (T 0 0)) (T 0) ∨ A.neg (argsAt M L d x y (T 0 0)) (T 0)) :
    Binary.member M L b g range (A.guard gate).pos ⟨d,C⟩
      (L.push 0 (V 0) x) (L.push 0 (V 0) y) V ↔
      range d x y ∧ A.pos (argsAt M L d x y (T 0 0)) (T 0) := by
  have uv := w.step.trans w.late
  have vt := w.next.dst.lt (Nat.zero_le _)
  have ut := Nat.le_of_lt (uv.before (Nat.zero_le _) (Nat.zero_le _))
  have eq := bounds.extend w.source w.gap₀ ut vt hx hy
  have hv := frontOf (w.usable.trans uv)
  have hr := Nat.le_trans (Nat.le_succ (r+3)) (Nat.le_trans gr.rb (Nat.le_of_lt gr.bh))
  have prep (a : range d x y) : Inputs L low cut d U x y := by
    obtain ⟨u,v,t⟩ := bounds.safe w.source w.gap₀ (w.step.src.lt (Nat.zero_le _)) hx hy a
    exact ⟨hx,hy,lx,ly,u,v,t⟩
  constructor
  · rintro ⟨hit,seen⟩
    have a := eq.mp hit
    refine ⟨a,(dec a).resolve_right ?_⟩
    intro neg
    have bad := (w.realize (prep a) gr.ord A gate hr gr.mp gr.mn (he a)).2 neg
    have os := ((w.old.trans w.gap).trans uv).before (Nat.zero_le _) (Nat.zero_le _)
    exact Qualified.direct qual (A.guard gate).hp hr (A.guard gate).hn hr gr.inputs
      bounds.move bounds.back w.source fa hc (Nat.lt_trans ha os) hv hH
      (Nat.lt_of_lt_of_le w.gap₀ ut) after (L.extOk hx hv.base ut vt) (L.extOk hy hv.base ut vt)
      (gr.inputs.edge (by omega) uv w.usable.sep hx lx)
      (gr.inputs.edge (by omega) uv w.usable.sep hy ly) hit seen bad
  · rintro ⟨a,pos⟩
    exact ⟨eq.mpr a,(w.realize (prep a) gr.ord A gate hr gr.mp gr.mn (he a)).1 pos⟩

def answerIndex (k g : Nat) := k+1+distance g+2

/-- One record, all query times and all pairs. The `dec` condition concerns
only the two input formula signs. Arbitrary partial signs are handled by
`Horizon.query` without this condition. -/
theorem fixed_record (sy : Sync s H len B P T) (hp : M.ok (T 0 0) p)
    (gate : Test (M.prod (L.prod L)) r E)
    (gr : Guards M L b (r+3) e g elig low cut pre (A.guard gate)) (ep : elig p (T 0))
    (bounds : Bounds M L b cut range) (hH : 6 ≤ H) (fa : Front s (B H+1) 5 C)
    (ha : C 5 < T 0 0) (ec : Eligible s C (T 0)) (fit : qualifiedIndex 2 g ≤ len) :
    ∃ z : Binary D, z.cell = C ∧ z.src = origin T P p (C 0) ∧
      (∀ k, qualifiedIndex 2 g ≤ k → k ≤ len →
        Full M L b g low range (A.guard gate) z.src z.cell (T k)) ∧
      ∀ k, qualifiedIndex 2 g ≤ k → lastIndex k g ≤ len →
      ∀ x y, L.ok (T k 0) x → L.ok (T k 0) y → low x (T k) → low y (T k) →
      let a := argsAt M L z.src x y (T (k+1) 0)
      (range z.src x y → E a (T (k+1))) →
      (range z.src x y → A.pos a (T (k+1)) ∨ A.neg a (T (k+1))) →
      let t := T (answerIndex k g)
      (Binary.member M L b g range (A.guard gate).pos z (L.push 0 (t 0) x) (L.push 0 (t 0) y) t
        ↔ range z.src x y ∧ A.pos a (T (k+1))) := by
  have hb : 2 ≤ b := by have := gr.rb; omega
  have hc := Nat.lt_of_le_of_lt (fa.mono (Nat.zero_le _) (Nat.le_refl _)) ha
  have good {j} (hj : qualifiedIndex 2 g ≤ j) (jl : j ≤ len) :=
    sync_full sy hp gr ep bounds.back bounds.safe hb hH fa ha ec hj jl
  refine ⟨⟨origin T P p (C 0),C⟩,rfl,rfl,fun j hj jl => good hj jl,?_⟩
  intro k hk kl x y hx hy lx ly a he dec t
  have h₂ : 2 ≤ k := by unfold qualifiedIndex lastIndex at hk; omega
  have h := syncHorizon sy hp hc hb gr.bh h₂ kl
  have hv : qualifiedIndex 2 g ≤ answerIndex k g := by unfold answerIndex; omega
  have vl : answerIndex k g ≤ len := by unfold answerIndex; unfold lastIndex at kl; omega
  have _initial := good (Nat.le_refl _) fit
  exact h.part.answer gate gr bounds hH fa rfl ha (good hv vl) h.last hx hy lx ly he dec

end LTF.E
