import LTF.TOP3.DigitFamily

/-! The selected name has grade one and its raw row consists
exactly of the chosen numerals. This description is independent
of the comparison index chosen at a later column. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

structure Chosen (g : Graded P raw rank s) (p : Env.Finite P b)
    (U E : M) (Q : M → M → Prop) (y : M) : Prop where
  ok : (slots g p).ok (S E) y
  grade : rank y = num 1
  row : Delivered P raw E (offered T h U E Q) y

theorem selectAt (g : Graded P raw rank s) (p : Env.Finite P b)
    (base : lt (num 1) h) (low : le h U) (within : le U E) (top : lt (S E) s)
    (f : Selection T h E Q) : ∃ y, Chosen g p U E Q y := by
  have e := lt_trans (lt_succ_self _) top
  have pos := lt_trans zero_lt_one base
  have hE := le_trans low within
  have a := family g pos low within e f
  have k {j x} (z : offered T h U E Q j x) : rank x = num 0 :=
    (g.base.first.mpr (old (lt_of_lt_of_le pos low) within e z)).2
  obtain ⟨y,r,t⟩ := g.answer (num 0) E
    (lt_of_le_of_lt (zero_le _) e) hE top _ a (fun _ _ z => Or.inr (k z))
  have bound : Below T (Tree p raw rank) (offered T h U E Q) E E := by
    intro j x z
    have l : lt (num 1) (T.action j E) :=
      lt_of_lt_of_le base (le_trans hE (T.act_ge (le_of_lt e) j))
    refine ⟨num 0,?_,treeZero g p (a.small z).2.2 (lt_trans zero_lt_one l) (k z)⟩
    rw [← numeral 0]
    exact succ_le_of_lt l
  exact ⟨y,⟨E,treeRow g p (le_refl E) hE a t bound⟩,by rw [numeral 0]; exact r,t⟩

theorem pick (g : Graded P raw rank s) (p : Env.Finite P b)
    (base : lt (num 1) h) (low : le h U) (within : le U E) (top : lt (S E) s)
    (f : Definable D) : ∃ y, Chosen g p U E (fun _ => D) y :=
  selectAt g p base low within top (fixed T h E f)

variable {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {L : Series T h H l} {J : Scale L R K N}

theorem Chosen.read (a : Chosen g p U E Q y)
    (lo : le n N) (seen : Seen L (spanSize n) C)
    (row : Row T h j) (size : le (T.action j (S E)) (C (num 0))) :
    (J.mem n).holds (x,P.push j y) C ↔
      ∃ i, Fits (T.action j U) i ∧ Q j i ∧ (J.level n).holds (x,beta i) C := by
  have sm := (seen.front (J.low lo)).bound (zero_le _)
  have e (z : M) := a.row.2 j _ z row size sm
  constructor
  · rintro ⟨z,m,w⟩
    obtain ⟨_,_,i,rfl,k,t⟩ := (e z).mp m
    exact ⟨i,k,t,w⟩
  rintro ⟨i,k,t,w⟩
  have f := lt_of_le_of_lt
    (le_trans (T.act_mono (le_of_lt (lt_succ_self E))) size) sm
  exact ⟨beta i,(e _).mpr ⟨row,f,i,rfl,k,t⟩,w⟩

#print axioms pick
#print axioms Chosen.read
end LTF.TOP3.Command.Heredity.Expiry.Digits
