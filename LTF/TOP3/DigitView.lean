import LTF.TOP3.DigitTurn

/-! Cut the edge at the guard actually read by the comparison.
This permits movements which do not preserve the full column. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

variable {F : M → M} {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {L : Series T h H l} {J : Scale L R K N}
open Names (omega)
open Relative (spanStep spanStart)

theorem projected {r : M}
    (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (l : le r H) (lim : lt (T.action q (C r)) s)
    (c : Compose T q j k) :
    Edge T h r (image T k F) (image T q C) ∧
      le (T.action k (S E)) (image T q C (num 0)) := by
  have low : Edge T h r (image T j F) C :=
    ⟨edge.src.cut l,edge.dst.cut l,
      edge.before l (zero_le _),fun i m => edge.atPos i (lt_of_lt_of_le m l)⟩
  have m := low.map lim
  rw [← c.image_eq] at m
  refine ⟨m,?_⟩
  rw [c.action]
  exact T.act_mono size

theorem oldOmega (base : lt (num 1) h) (a : le h u) (b : lt u s) :
    Ok s u (omega M) := ⟨b,Names.omegaDepth (lt_of_lt_of_le base a)⟩

theorem readOmega (g : Graded P raw rank s)
    (base : lt (num 1) h) (a : le h u) (b : lt u s) :
    raw u x (omega M) ↔ ∃ i, x = beta i ∧ Fits u i := by
  rw [g.base.entry (oldOmega base a b)]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨i,rfl⟩ := Names.memOmega.mp w
    exact ⟨_,rfl,o.2.ordBound.2⟩
  rintro ⟨i,rfl,f⟩
  exact ⟨⟨b,Names.ordFits _ (lt_of_lt_of_le (lt_trans zero_lt_one base) a) f⟩,
    Names.memOmega.mpr ⟨i,rfl⟩⟩

theorem moveOmega (g : Graded P raw rank s)
    (base : lt (num 1) h) (a : le h u) (b : lt u s)
    (r : Row T h j) (t : lt (T.action j u) s) :
    P.push j (omega M) = omega M :=
  (g.base.step (oldOmega base a b) r t).trans
    (Names.omegaPush base (lt_of_le_of_lt a b) r)

theorem Chosen.oldRow (a : Chosen g p U E Q y) (low : le U E)
    (base : lt (num 1) h) (b : le h u) (t : lt u s)
    (r : Row T h j) (size : le (T.action j (S E)) u)
    (hit : raw u x (P.push j y)) : raw u x (omega M) := by
  obtain ⟨_,_,i,rfl,f,_⟩ := (a.row.2 _ _ _ r size t).mp hit
  exact (readOmega g base b t).mpr
    ⟨i,rfl,f.mono (le_trans (T.act_mono (le_trans low (le_of_lt (lt_succ_self _)))) size)⟩

#print axioms Chosen.oldRow
end LTF.TOP3.Command.Heredity.Expiry.Digits
