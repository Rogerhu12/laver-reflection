import LTF.RULES.RankTailOwnResponses
import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.RankTailWindowRecode
import LTF.RULES.BitOrder

/-! Maximize finite sets of own clauses which coexist cofinally on
one actual original table. The maximum ranges over genuine tables,
not separate responses for the individual keys. -/
namespace LTF.RULES.RankTail.OwnBatches
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop} {Scope : M → Prop}
variable {h batch cut table smaller bound chosen key : M}

def AllOwn (h batch cut table : M) :=
  ∀ key, bit batch key → OwnResponses.OwnReady h cut key table

theorem allOwnDefined (h : M) : Definable₃ (AllOwn h) := by
  unfold Definable₃ AllOwn
  repeat' first
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply dp_bit
    | apply dt_var
    | apply dt_const
    | apply dp_imp
    | apply dp_all

theorem AllOwn.lower (ready : AllOwn h batch cut table) (below : le smaller cut) :
    AllOwn h batch smaller table :=
  fun key added => OwnResponses.OwnReady.lower (ready key added) below

def Family (h : M) (F : M → M → Prop) (batch cut table : M) :=
  F cut table ∧ AllOwn h batch cut table

theorem familyDefined (h : M) (defined : Definable₂ F) (batch : M) :
    Definable₂ (Family h F batch) := by
  unfold Definable₂ Family
  repeat' first
    | apply app₂ defined
    | apply app₃ (allOwnDefined h)
    | apply dt_var
    | apply dt_const
    | apply dp_and

theorem Family.restrict (closed : ExtendibleTables.Closed F)
    (good : Family h F batch cut table) (below : le smaller cut) :
    Family h F batch smaller table :=
  ⟨closed below good.1,AllOwn.lower good.2 below⟩

theorem familyClosed (closed : ExtendibleTables.Closed F) :
    ExtendibleTables.Closed (Family h F batch) :=
  fun below good => Family.restrict closed good below

def Cofinal (h : M) (F : M → M → Prop) (batch : M) :=
  ∀ cut, ∃ table, Family h F batch cut table

theorem cofinalDefined (h : M) (defined : Definable₂ F) :
    Definable (Cofinal h F) := by
  unfold Definable Cofinal Family
  repeat' first
    | apply app₂ defined
    | apply app₃ (allOwnDefined h)
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex
    | apply dp_all

def Candidate (h : M) (F : M → M → Prop) (Scope : M → Prop)
    (bound chosen batch : M) :=
  lt batch (pow (num 2) bound) ∧ bit batch chosen ∧
    (∀ key, bit batch key → Scope key) ∧ Cofinal h F batch

theorem candidateDefined (h : M) (defined : Definable₂ F)
    (scope : Definable Scope) (bound chosen : M) :
    Definable (Candidate h F Scope bound chosen) := by
  unfold Definable Candidate
  repeat' first
    | apply app₁ (cofinalDefined h defined)
    | apply app₁ scope
    | apply dp_bit
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all

/-- The initial singleton has one actual common table at every cut. -/
theorem singleton (within : lt chosen bound) (eligible : Scope chosen)
    (every : ∀ cut, ∃ table, F cut table ∧ OwnResponses.OwnReady h cut chosen table) :
    ∃ batch, Candidate h F Scope bound chosen batch := by
  have dp : Definable (fun key : M => key = chosen) := by
    unfold Definable
    exact dp_eq (dt_var 0) (dt_const chosen)
  obtain ⟨batch,small,records⟩ := Coded.boundedCode dp bound
    (fun key equal => equal.symm ▸ within)
  refine ⟨batch,small,(records chosen).mpr rfl,?_,?_⟩
  · intro key hit
    exact ((records key).mp hit).symm ▸ eligible
  · intro cut
    obtain ⟨table,good,own⟩ := every cut
    refine ⟨table,good,?_⟩
    intro key hit
    exact ((records key).mp hit).symm ▸ own

private theorem boundedMaximum {P : M → Prop}
    (defined : Definable P) (bound : M)
    (bounded : ∀ code, P code → lt code bound)
    (inhabited : ∃ code, P code) :
    ∃ code, P code ∧ ∀ other, P other → le other code := by
  let Upper := fun top : M => ∀ code, P code → lt code top
  have dp : Definable Upper := by
    unfold Definable Upper
    apply dp_all
    exact dp_imp (app₁ defined (dt_var 0)) (dp_lt (dt_var 0) (dt_var 1))
  obtain ⟨top,upper,least⟩ := Names.least dp bound bounded
  rcases zero_or_succ top with zero | ⟨last,equal⟩
  · obtain ⟨code,present⟩ := inhabited
    exact (not_lt_zero code (zero ▸ upper code present)).elim
  · subst top
    have present : P last := by
      apply Classical.byContradiction
      intro missing
      have lower : Upper last := by
        intro code hit
        rcases lt_succ.mp (upper code hit) with low | same
        · exact low
        · exact (missing (same ▸ hit)).elim
      exact least last (lt_succ_self last) lower
    exact ⟨last,present,fun code hit => lt_succ.mp (upper code hit)⟩


structure Saturated (h : M) (F : M → M → Prop) (Scope : M → Prop)
    (bound chosen : M) where
  code : M
  member : Candidate h F Scope bound chosen code
  largest : ∀ other, Candidate h F Scope bound chosen other → le other code

theorem choose (defined : Definable₂ F) (scope : Definable Scope)
    (initial : ∃ batch, Candidate h F Scope bound chosen batch) :
    Nonempty (Saturated h F Scope bound chosen) := by
  obtain ⟨code,member,largest⟩ :=
    boundedMaximum (candidateDefined h defined scope bound chosen)
      (pow (num 2) bound) (fun _ good => good.1) initial
  exact ⟨⟨code,member,largest⟩⟩

theorem Saturated.absorbs (state : Saturated h F Scope bound chosen)
    {other : M} (candidate : Candidate h F Scope bound chosen other)
    (includes : ∀ key, bit state.code key → bit other key) :
    ∀ key, bit other key → bit state.code key := by
  have same : state.code = other :=
    le_antisymm (BitOrder.subset includes) (state.largest other candidate)
  simpa only [same] using (fun key (hit : bit other key) => hit)

/-- A new eligible key which coexists cofinally with the entire
selected batch is already in that batch. Every witness in the
premise is one original table satisfying both sets of own clauses. -/
theorem Saturated.memberOfCofinal (state : Saturated h F Scope bound chosen)
    (within : lt key bound) (eligible : Scope key)
    (together : ∀ cut, ∃ table, Family h F state.code cut table ∧
      OwnResponses.OwnReady h cut key table) : bit state.code key := by
  have dp : Definable (fun index : M => bit state.code index ∨ index = key) := by
    unfold Definable
    exact dp_or (dp_bit (dt_const state.code) (dt_var 0))
      (dp_eq (dt_var 0) (dt_const key))
  obtain ⟨other,small,records⟩ := Coded.boundedCode dp bound (by
    intro index hit
    rcases hit with old | equal
    · exact Coded.codeBitBelow state.member.1 old
    · exact equal.symm ▸ within)
  have includes : ∀ index, bit state.code index → bit other index :=
    fun index hit => (records index).mpr (.inl hit)
  have candidate : Candidate h F Scope bound chosen other := by
    refine ⟨small,includes chosen state.member.2.1,?_,?_⟩
    · intro index hit
      rcases (records index).mp hit with old | equal
      · exact state.member.2.2.1 index old
      · exact equal.symm ▸ eligible
    · intro cut
      obtain ⟨table,good,extra⟩ := together cut
      refine ⟨table,good.1,?_⟩
      intro index hit
      rcases (records index).mp hit with old | equal
      · exact good.2 index old
      · exact equal.symm ▸ extra
  exact state.absorbs candidate includes key ((records key).mpr (.inr rfl))

theorem Saturated.complete (state : Saturated h F Scope bound chosen)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F) (requested : M) :
    ∃ table, Family h F state.code requested table ∧
      ExtendibleTables.Extendible (Family h F state.code) requested table :=
  ExtendibleTables.complete (familyDefined h defined state.code)
    (familyClosed (h := h) (F := F) (batch := state.code) closed)
    state.member.2.2.2 requested

#print axioms familyDefined
#print axioms cofinalDefined
#print axioms singleton
#print axioms choose
#print axioms Saturated.memberOfCofinal
#print axioms Saturated.complete
end LTF.RULES.RankTail.OwnBatches
