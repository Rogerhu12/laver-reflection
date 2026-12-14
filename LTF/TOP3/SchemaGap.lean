import LTF.TOP3.SchemaFunction

/-! T3-R. An object containing members with unbounded labels must
contain every numeral. Consequently no separation line can select
a cofinal proper subset of omega. No replacement line can have an
unbounded-label image of omega omitting even one numeral. -/
namespace LTF.TOP3.High.Schema
open LTF.A.Model LTF.H6
open LTF.B (Fm ZAx)
open LTF.B.Fm (setAt Holds)
open LTF.B.ZFHelpers (bindBelow close span above exF andF)
open LTF.TOP3.Signs (Base Env beta)
variable {M : Type} [Ops M] [IsPA M] {p : Fm}


def Sparse (M : Type) [Ops M] [IsPA M] (p : Fm) :=
  ∃ (η : Env M) (k : M), ¬ Holds rel (setAt η 0 (beta k)) p ∧
    ∀ i, ∃ j, lt i j ∧ Holds rel (setAt η 0 (beta j)) p

def Misses (M : Type) [Ops M] [IsPA M] (p : Fm) :=
  ∃ (η : Env M) (f : M → Base M) (k : M),
    (∀ i, At p η (beta i) (f i) ∧ ∀ y, At p η (beta i) y → y = f i) ∧
    (∀ i, f i ≠ beta k) ∧ ∀ i, ∃ j, lt i (f j).val

private theorem member (i : M) : rel (beta i) (Omega.omegaObj (num 0)) :=
  (Omega.omegaRow _).mpr ⟨i,rfl⟩

theorem Sparse.bad (sp : Sparse M p) : ¬ Pieces.Good (num (ZAx.sep p).form.code : M) := by
  rintro good
  obtain ⟨η,k,no,inf⟩ := sp
  obtain ⟨Y,row⟩ := separation good η (Omega.omegaObj (num 0))
  rcases Signs.bottom Y with bounded | all
  · obtain ⟨j,ltj,hit⟩ := inf Y.val
    have b := bounded _ ((row _).mpr ⟨member j,hit⟩)
    exact lt_asymm (lt_trans ltj (snd_lt_pair _ _)) b
  · exact no ((row _).mp (all k)).2

theorem Misses.bad (miss : Misses M p) : ¬ Pieces.Good (num (ZAx.repl p).form.code : M) := by
  rintro good
  obtain ⟨η,f,k,func,no,inf⟩ := miss
  have total : ∀ x : Base M, rel x (Omega.omegaObj (num 0)) →
      ∃ y, At p η x y ∧ ∀ z, At p η x z → z = y := by
    intro x hx
    obtain ⟨i,he⟩ := (Omega.omegaRow x).mp hx
    rw [show x = beta i from Subtype.ext he]
    exact ⟨f i,func i⟩
  obtain ⟨Y,row⟩ := replacement good η (Omega.omegaObj (num 0)) total
  rcases Signs.bottom Y with bounded | all
  · obtain ⟨j,hj⟩ := inf Y.val
    exact lt_asymm hj (bounded _ ((row _).mpr ⟨_,member j,(func j).1⟩))
  · obtain ⟨x,m,h⟩ := (row _).mp (all k)
    obtain ⟨i,he⟩ := (Omega.omegaRow x).mp m
    rw [show x = beta i from Subtype.ext he] at h
    exact no i ((func i).2 _ h).symm

theorem difference (M : Type) [Ops M] [IsPA M] :
    Sparse M (.neg (.eq 0 1)) := by
  refine ⟨fun _ => beta (num 0),num 0,fun h => h rfl,fun i =>
    ⟨S i,lt_succ_self _,?_⟩⟩
  change beta (S i) ≠ beta (num 0)
  exact fun h => succ_ne_zero i (Names.ord_inj (congrArg Subtype.val h)).2

theorem aboveZero (M : Type) [Ops M] [IsPA M] :
    Sparse M (.mem 1 0) := by
  refine ⟨fun _ => beta (num 0),num 0,Omega.zero _ _,fun i =>
    ⟨S i,lt_succ_self _,?_⟩⟩
  exact Signs.betaMem.mpr (zero_lt_succ i)

theorem nonempty (M : Type) [Ops M] [IsPA M] :
    Sparse M (.neg (B.emptyAt 0)) := by
  refine ⟨fun _ => beta (num 0),num 0,fun h => h ((B.holds_emptyAt 0).mpr
    (Omega.zero _)),fun i => ⟨S i,lt_succ_self _,?_⟩⟩
  intro h
  exact (B.holds_emptyAt 0).mp h (beta i) (Signs.betaMem.mpr (lt_succ_self _))

theorem successor (M : Type) [Ops M] [IsPA M] :
    Misses M (B.succAt 0 1) := by
  refine ⟨fun _ => beta (num 0),fun i => beta (S i),num 0,?_,?_,?_⟩
  · intro i
    refine ⟨(B.holds_succAt 0 1).mpr (Omega.step _ i),?_⟩
    intro y hy
    have step : B.IsSucc rel (beta i) y := (B.holds_succAt 0 1).mp hy
    exact Semantics.extensional fun z => (step z).trans ((Omega.step _ i z).symm)
  · exact fun i h => succ_ne_zero i (Names.ord_inj (congrArg Subtype.val h)).2
  · exact fun i => ⟨i,lt_trans (lt_succ_self i) (snd_lt_pair _ _)⟩

#print axioms Sparse.bad
#print axioms Misses.bad
#print axioms successor
end LTF.TOP3.High.Schema
