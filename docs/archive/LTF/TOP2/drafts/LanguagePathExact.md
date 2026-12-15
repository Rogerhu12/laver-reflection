import LTF.TOP2.LanguagePathHeight

/-!
# The exact finite ordinal test in Full

An arbitrary representative of a numeral has the ordinal property
at each comparison point. Thus the single relation used for equality
can be recovered from the path tests on this part of the domain.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Short
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta Fits fits_iff)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b j k x y z n m U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

section
variable (G : Graded P raw rank s) (base : le h s)
include G base

theorem membersOfNumber (ok : Ok s U (beta n)) (eq : Full p raw U x (beta n))
    (a : presentIn p raw U y x) :
    ∃ i, lt i n ∧ Full p raw U y (beta i) := by
  have self : Full p raw U y y := by
    obtain ⟨_,_,e⟩ := a
    exact fullSelf G p e.unpack.2.1
  exact (presentBeta G ok).mp (presentCongr G base self eq a)

theorem closedNumber (ok : Ok s U (beta n)) (eq : Full p raw U x (beta n)) :
    ClosedAt p raw U x := by
  intro y yx z zy
  obtain ⟨j,jl,jr⟩ := membersOfNumber G base ok eq yx
  obtain ⟨i,il,ir⟩ := membersOfNumber G base (Look.betaBelow ok jl) jr zy
  have l := lt_trans il jl
  exact (presentedBelow G base (Look.betaBelow ok l) ok ir eq).mpr l

theorem ordinalNumber (ok : Ok s U (beta n)) (eq : Full p raw U x (beta n)) :
    OrdAt p raw U x := by
  refine ⟨closedNumber G base ok eq,?_,?_⟩
  · intro y yx
    obtain ⟨i,l,e⟩ := membersOfNumber G base ok eq yx
    exact closedNumber G base (Look.betaBelow ok l) e
  intro y z yx zx
  obtain ⟨i,il,ir⟩ := membersOfNumber G base ok eq yx
  obtain ⟨j,jl,jr⟩ := membersOfNumber G base ok eq zx
  have oi := Look.betaBelow ok il
  have oj := Look.betaBelow ok jl
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inr (.inl ((presentedBelow G base oi oj ir jr).mpr h))
  · exact .inl (Full.chain G ir (Full.rev G jr))
  exact .inr (.inr ((presentedBelow G base oj oi jr ir).mpr h))

end

theorem matchesIff (pos : lt (num 0) h) (base : le h U)
    (ox : (slots g p).ok U x) (fit : Fits U (S n)) :
    Full p raw U x (beta n) ↔
      Throughout p raw U x ∧ Look.path raw U x n ∧ (look g p).absent U x (S n) := by
  refine ⟨?_,fun ⟨o,a,b⟩ => matchesOrdinal pos base ox o fit a b⟩
  intro eq
  have sm := (g.context.initial (oldOk g ox)).1
  have low := lt_of_le_of_lt base sm
  have fs := fits_iff.mpr (lt_trans (lt_succ_self _) (fits_iff.mp fit))
  have ok : Ok s U (beta n) := ⟨sm,Names.ordFits _ (lt_of_lt_of_le pos base) fs⟩
  have move (j) (row : Row T h j) (small : lt (T.action j U) s) :
      Full p raw (T.action j U) (P.push j x) (beta n) := by
    have e := Full.act g eq row small
    rw [g.base.step ok row small,Names.betaPush pos low row] at e
    exact e
  refine ⟨?_,Full.path g (le_of_lt low) (Full.rev g eq) n
    ((Look.betaPath g.context.rows g.base ok n).mpr (le_refl _)),?_⟩
  · intro j V row size lim
    have ge := le_trans (T.act_ge (le_of_lt sm) j) size
    have now : Ok s V (beta n) := ⟨lim,ok.2.mono ge ge⟩
    exact ordinalNumber g (le_of_lt low) now
      (Full.raise g (move j row (lt_of_le_of_lt size lim)) size lim)
  intro j row lim path
  have ge := T.act_ge (le_of_lt sm) j
  have now : Ok s (T.action j U) (beta n) := ⟨lim,ok.2.mono ge ge⟩
  have seen := Full.path g (le_of_lt low) (move j row lim) (S n) path
  exact not_lt_of_le ((Look.betaPath g.context.rows g.base now _).mp seen) (lt_succ_self _)

#print axioms ordinalNumber
#print axioms matchesIff
end LTF.TOP3.Command.Heredity.Expiry.Short
