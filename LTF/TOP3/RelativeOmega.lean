import LTF.TOP3.RelativeFirst

/-! A section of omega contains only boundedly many numeral codes
at a time. A row returning from the next column sends its bound to
the test height without changing any of the tested numerals. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

open Names (beta omega)

def Section (P : Slots T h M) (raw : M → M → M → Prop) (U y : M) :=
  ∀ j, Row T h j → lt (T.action j U) s →
    ∀ v z, raw v z (P.push j y) ↔ H6.Names.mem z (omega M) ∧ Names.Ok s (T.action j U) z

theorem mapOmega (J : Tower L R g m) (p : lt (num 1) h)
    (f : Front s h r C) (w : Row T h j) (u : lt (T.action j (C (num 0))) s) :
    P.push j (omega M) = omega M := by
  have b : Names.Ok s (C (num 0)) (omega M) :=
    ⟨f.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le p f.start)⟩
  rw [J.original.step b w u,Names.omegaPush p (lt_of_le_of_lt f.start b.1) w]

theorem projected (J : Tower L R g m) (d : le (one M) m)
    (p : lt (num 1) h) (edge : Edge T h H F C)
    (o : P.ok (C (num 0)) y) (k : g y = one M)
    (a : Section P raw (F (num 0)) y)
    (seen : Seen L (add (one M) (one M)) C)
    (w : Row T h j) (u : lt (T.action j (C (two M))) s)
    (x₀ : Names.Ok s (image T j C (num 0)) x) (t : H6.Names.mem x (omega M)) :
    ¬ (J.mem (num 0)).deny.holds (x,P.push j y) (image T j C) := by
  have hi := J.low d
  rw [firstRank] at hi
  obtain ⟨q,hq⟩ := edge.atPos (one M) (lt_of_lt_of_le (lt_succ_self _) hi)
  have row : Row T h q :=
    ⟨hq.row.small,fun i b => hq.row.fix _ (lt_of_lt_of_le b edge.src.start)⟩
  let r := T.star j q
  have hr : Row T h r := row.lift edge.src.base j
  have guard : lt (T.action r (image T j C (one M))) s := by
    change lt (T.action (T.star j q) (T.action j (C (one M)))) s
    rw [T.act_intertwine]
    exact lt_of_le_of_lt (T.act_mono hq.guard) u
  have f := ((edge.dst.cut hi).map u).cut (le_of_lt (lt_succ_self _))
  have m := (f.map guard).bound (zero_le _)
  obtain ⟨b,c⟩ := compose T r j
  have top : lt (T.action b (C (num 0))) s := by rw [c.action]; exact m
  have ord : T.action b (F (num 0)) = image T j C (num 0) := by
    rw [c.action]
    unfold r image
    rw [T.act_intertwine,hq.agree _ (zero_le _)]
  have act : lt (T.action b (F (num 0))) s := by rw [ord]; exact x₀.1
  have hit := (a b (c.row hr w) act (T.action b (C (num 0))) x).mpr ⟨t,by rw [ord]; exact x₀⟩
  have fixed : P.push r x = x := by
    obtain ⟨i,rfl⟩ := Names.memOmega.mp t
    rw [J.original.step x₀ hr m,Names.betaPush J.pos (lt_of_le_of_lt edge.src.start
      (edge.src.bound (zero_le _))) hr]
  intro no
  have no' := no r hr (by rw [add_zero]; exact guard)
  change ¬ (J.mem (num 0)).holds (P.push r x,P.push r (P.push j y))
    (image T r (image T j C)) at no'
  rw [P.mul o hr w c top,fixed,← c.image_eq] at no'
  have ok := P.valid o (c.row hr w) top
  have gt : le (g (P.push b y)) (one M) := by rw [J.grades.stable o (c.row hr w) top,k]; exact le_refl _
  have okx : P.ok (image T b C (num 0)) x := R.member ok hit
  exact no' ((J.readZero (seenPush seen (c.row hr w) top) top okx ok gt).mpr hit)

#print axioms projected
end Tower
end LTF.TOP3.Command.Relative
