import LTF.TOP3.DigitEquality

/-! Select precisely the numerals accepted by a prefix after one
specified assignment update. The source tuple and the tested index
are fixed before any of the row images are chosen. -/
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

variable {r d e a o : M} {B : Prefix (Env.slots (finite g p) d) r}
open Relative (update slice Return)

def sampled (T : Table s t) (U : M) (A : M → M → Prop) (j i : M) :=
  ∃ u, ActionAt T j U u ∧ Fits u i ∧ A j (beta i)

theorem sample (base : lt (num 0) h) (low : le h U)
    (within : le U E) (top : lt E s)
    {A : M → M → Prop} (f : Family (slots g p) E A) :
    Selection T h E (sampled T U A) where
  defin := by
    unfold Definable₂ sampled
    apply dp_ex
    exact dp_and (dpActionAt (T := T) (dt_var 1) (dt_const U) (dt_var 0))
      (dp_and (app₂ Names.fitsDef (dt_var 0) (dt_var 2))
        (app₂ f.defin (dt_var 1)
          (dt_pair (dt_const (mul (num 2) (num 0))) (dt_var 2))))
  congr := by
    rintro j k i row w eq ⟨_,⟨_,rfl⟩,fit,t⟩
    rw [eq _ within] at fit
    exact ⟨_,⟨w.small,rfl⟩,fit,f.congr row w eq t⟩
  move := by
    rintro j k q i row w c m ⟨_,⟨_,rfl⟩,fit,t⟩
    have l := le_trans (T.act_mono within) (le_of_lt (f.small t).2.1)
    have o : Ok s (T.action j E) (beta i) :=
      ⟨(f.small t).2.1,Names.ordFits _
        (lt_of_lt_of_le base (le_trans (le_trans low within) (T.act_ge (le_of_lt top) _)))
        (fit.mono (T.act_mono within))⟩
    have v := f.move w c m t
    rw [c.action] at m
    change A k (P.push q (beta i)) at v
    rw [g.base.step o w m,Names.betaPush base
      (lt_of_le_of_lt (le_trans low within) top) w i] at v
    refine ⟨_,⟨(c.row w row).small,rfl⟩,?_,v⟩
    rw [c.action]
    exact fit.mono (T.act_ge l q)

abbrev numbers (B : Prefix (Env.slots (finite g p) d) r)
    (F : M → M) (H o e : M) :=
  sampled T (F (num 0)) (update (finite g p) B F H o e)

theorem inColumn (base : lt (num 1) h) (front : Front s h H F)
    (size : lt (S (F H)) s)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (fam : Family (Env.slots (finite g p) d) (F H) (slice B F H)) (o : M) :
    ∃ y, Chosen g p (F (num 0)) (F H) (numbers B F H o e) y := by
  have l := front.mono (zero_le _) (le_refl _)
  exact selectAt g p base front.start l size
    (sample (lt_trans zero_lt_one base) front.start l front.top
      (Relative.updateFamily (restrictedLocal g p) front old fam o))

#print axioms inColumn
end LTF.TOP3.Command.Heredity.Expiry.Digits
