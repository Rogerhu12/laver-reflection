import LTF.TOP3.NameMatrix

/-! A false unbounded prefix requires no search for an upper bound
on witnesses. Every challenge either fails naturalness immediately
or supplies the next exact numerical parameter for the child row. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}
variable {J : Setup T η H ℓ X n r}

open LTF.I.Translate.PrefixPA (Accept)

theorem blockZero (h : MatrixOK J x d p) : BlockOK J (num 0) x d p := by
  intro a da bad e src
  exact ((h a da).2 e src).2 (fun yes => bad ((I.Translate.PrefixPA.zero ..).mpr yes))

theorem blockSucc (h : BlockOK J k x (S d) p) : BlockOK J (S k) x d (wrap d p) := by
  intro a da bad e src low w z step eq
  have init : supplied J.chain.series J.base n a d w := by
    change Input n (cap T J.base) a d w.arg
    rw [eq]
    exact src
  apply J.logic.forbidAt low step init
  intro w u y edge own hit
  obtain ⟨t,load⟩ := get u (exLow low).1
  have small := (exLow low).2
  have nat := naturalAnswer J.read J.high J.logic J.one (conjLow small).1 load
  apply Test.after edge (conjCost ..)
  intro z split
  obtain ⟨v,first,last⟩ := Frame.lastTwo split
  apply J.logic.andNo small last
  by_cases ok : ∃ i, t = beta i
  · obtain ⟨i,rfl⟩ := ok
    have no : ¬ Accept k x (pair i a) :=
      fun yes => bad ((I.Translate.PrefixPA.succ ..).mpr ⟨i,yes⟩)
    have body := h _ (drops_next i da) no _ (prepend own hit load) (conjLow small).2
    exact .inr (Test.after first (le_add_left ..) (fun part => body part rfl))
  exact .inl (nat.no ok first (le_add_right ..))

theorem BlockOK.reject (h : BlockOK J k x (num 0) p)
    (bad : ¬ Accept k x (num 0)) (low : lt p n)
    {w z : World J.chain.series J.base n}
    (step : (frame J.chain.series J.base n).Step p w z) :
    (signs J.chain.series J.base r J.high p).neg z := by
  apply h _ (drops_start _) bad w.arg _ low step rfl
  refine ⟨drops_start _,?_⟩
  intro i l eq
  rw [add_succ] at eq
  exact (succ_ne_zero _ eq.symm).elim

#print axioms blockSucc
#print axioms BlockOK.reject
end LTF.TOP3.Command.Names.Decode
