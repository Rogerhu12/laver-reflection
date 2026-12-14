import LTF.H6.Domain

/-! Internal finite preference over definable candidate objects.
The selected object remains an actual member of the candidate family.
The observation relation may read coded tables or other finite data;
no quantification over predicates and no compactness principle is used. -/
namespace LTF.RULES.FinitePreference
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {V : M → M → Prop}
variable {k t u : M}

def Agree (V : M → M → Prop) (k t u : M) :=
  ∀ c, lt c k → (V t c ↔ V u c)

def Preferred (P : M → Prop) (V : M → M → Prop) (k t : M) :=
  P t ∧ ∀ u, P u → ∀ c, lt c k → Agree V c t u → V u c → V t c

theorem preferredDefined (dp : Definable P) (dv : Definable₂ V) :
    Definable₂ (Preferred P V) := by
  unfold Definable₂ Preferred Agree
  repeat' first
    | apply app₁ dp
    | apply app₂ dv
    | apply dt_var
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

/-- Earlier observation indices take priority. Each successor step
chooses an actual candidate agreeing with the already chosen prefix. -/
theorem maximize (dp : Definable P) (dv : Definable₂ V)
    (inhabited : ∃ t, P t) (k : M) : ∃ t, Preferred P V k t := by
  let R := fun k => ∃ t, Preferred P V k t
  have defined : Definable R := by
    unfold Definable R
    apply dp_ex
    apply app₂ (preferredDefined dp dv) <;> apply dt_var
  apply induction_on k defined
  · obtain ⟨t,present⟩ := inhabited
    exact ⟨t,present,fun _ _ c low => (not_lt_zero c low).elim⟩
  · intro k previous
    obtain ⟨t,present,best⟩ := previous
    by_cases better : ∃ u, P u ∧ Agree V k t u ∧ V u k
    · obtain ⟨u,valid,keep,yes⟩ := better
      refine ⟨u,valid,?_⟩
      intro v candidate c low agreement bitAt
      rcases lt_succ.mp low with lower | equal
      · apply (keep c lower).mp
        apply best v candidate c lower
        · intro d below
          exact (keep d (lt_trans below lower)).trans (agreement d below)
        · exact bitAt
      · subst c
        exact yes
    · refine ⟨t,present,?_⟩
      intro v candidate c low agreement bitAt
      rcases lt_succ.mp low with lower | equal
      · exact best v candidate c lower agreement bitAt
      · subst c
        exact (better ⟨v,candidate,agreement,bitAt⟩).elim

theorem Preferred.noRepair (best : Preferred P V k t) (candidate : P u)
    {c : M} (small : lt c k) (agreement : Agree V c t u)
    (old : ¬ V t c) (new : V u c) : False :=
  old (best.2 u candidate c small agreement new)

/-- A candidate which never loses a true observed bit cannot gain a
false bit over the preferred candidate. The proof is internal code
induction, so the observation interval may be nonstandard. -/
theorem Preferred.monotone (dv : Definable₂ V)
    (best : Preferred P V k t) (candidate : P u)
    (keep : ∀ c, lt c k → V t c → V u c) : Agree V k t u := by
  let R := fun c => lt c k → (V t c ↔ V u c)
  have defined : Definable R := by
    unfold Definable R
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const k)
    · apply dp_iff
      · apply app₂ dv
        · apply dt_const
        · apply dt_var
      · apply app₂ dv
        · apply dt_const
        · apply dt_var
  intro c small
  suffices R c from this small
  apply strong_induction_on c defined
  intro c ih low
  refine ⟨keep c low,fun yes => best.2 u candidate c low ?_ yes⟩
  intro d below
  exact ih d below (lt_trans below low)

/-- Rectangular lexicographic preference: the first coordinate is
the priority level, and the second scans all observations at that
level. Coordinates are packed only for the observation relation. -/
def Ranked (P : M → Prop) (V : M → M → Prop) (cols rows t : M) :=
  P t ∧ ∀ u, P u → ∀ r c, lt r rows → lt c cols →
    (∀ q d, lt q r → lt d cols → (V t (pair q d) ↔ V u (pair q d))) →
    (∀ d, lt d c → (V t (pair r d) ↔ V u (pair r d))) →
    V u (pair r c) → V t (pair r c)

theorem rankedDefined (dp : Definable P) (dv : Definable₂ V) (cols : M) :
    Definable₂ (Ranked P V cols) := by
  unfold Definable₂ Ranked
  repeat' first
    | apply app₁ dp
    | apply app₂ dv
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

/-- The priority levels themselves are an arbitrary internal finite
interval. This supplies structural-degree priority without assuming
that the arithmetic pairing function orders pairs lexicographically. -/
theorem maximizeRanked (dp : Definable P) (dv : Definable₂ V)
    (inhabited : ∃ t, P t) (cols rows : M) :
    ∃ t, Ranked P V cols rows t := by
  let R := fun rows => ∃ t, Ranked P V cols rows t
  have defined : Definable R := by
    unfold Definable R
    apply dp_ex
    apply app₂ (rankedDefined dp dv cols) <;> apply dt_var
  apply induction_on rows defined
  · obtain ⟨t,present⟩ := inhabited
    exact ⟨t,present,fun _ _ r _ low => (not_lt_zero r low).elim⟩
  · intro rows previous
    obtain ⟨t,present,best⟩ := previous
    let Q := fun u => P u ∧ ∀ r c, lt r rows → lt c cols →
      (V t (pair r c) ↔ V u (pair r c))
    have dq : Definable Q := by
      unfold Definable Q
      repeat' first
        | apply app₁ dp
        | apply app₂ dv
        | apply dt_pair
        | apply dt_const
        | apply dt_var
        | apply dp_lt
        | apply dp_and
        | apply dp_imp
        | apply dp_iff
        | apply dp_all
    let W := fun u c => V u (pair rows c)
    have dw : Definable₂ W := by
      unfold Definable₂ W
      apply app₂ dv
      · apply dt_var
      · apply dt_pair
        · apply dt_const
        · apply dt_var
    have nonempty : ∃ u, Q u :=
      ⟨t,present,fun _ _ _ _ => Iff.rfl⟩
    obtain ⟨u,valid,preferred⟩ := maximize dq dw nonempty cols
    refine ⟨u,valid.1,?_⟩
    intro v candidate r c rowSmall colSmall earlier sameRow yes
    rcases lt_succ.mp rowSmall with lower | equal
    · apply (valid.2 r c lower colSmall).mp
      apply best v candidate r c lower colSmall
      · intro q d lowQ lowD
        exact (valid.2 q d (lt_trans lowQ lower) lowD).trans
          (earlier q d lowQ lowD)
      · intro d lowD
        exact (valid.2 r d lower (lt_trans lowD colSmall)).trans
          (sameRow d lowD)
      · exact yes
    · subst r
      have qualified : Q v := ⟨candidate,fun q d lowQ lowD =>
        (valid.2 q d lowQ lowD).trans (earlier q d lowQ lowD)⟩
      exact preferred v qualified c colSmall sameRow yes

theorem Ranked.noRepair {rows r c : M}
    (best : Ranked P V k rows t) (candidate : P u)
    (smallR : lt r rows) (smallC : lt c k)
    (earlier : ∀ q d, lt q r → lt d k →
      (V t (pair q d) ↔ V u (pair q d)))
    (sameRow : ∀ d, lt d c → (V t (pair r d) ↔ V u (pair r d)))
    (old : ¬ V t (pair r c)) (new : V u (pair r c)) : False :=
  old (best.2 u candidate r c smallR smallC earlier sameRow new)

/-- Preserving all lower priority levels and only adding true bits
at one level cannot strictly improve a preferred candidate. This
allows several aliases at the same structural degree to change. -/
theorem Ranked.monotoneRow {rows r : M} (dv : Definable₂ V)
    (best : Ranked P V k rows t) (candidate : P u) (smallR : lt r rows)
    (earlier : ∀ q d, lt q r → lt d k →
      (V t (pair q d) ↔ V u (pair q d)))
    (keep : ∀ d, lt d k → V t (pair r d) → V u (pair r d)) :
    ∀ d, lt d k → (V t (pair r d) ↔ V u (pair r d)) := by
  let Q := fun v => P v ∧ ∀ q d, lt q r → lt d k →
    (V t (pair q d) ↔ V v (pair q d))
  let W := fun v d => V v (pair r d)
  have dw : Definable₂ W := by
    unfold Definable₂ W
    apply app₂ dv
    · apply dt_var
    · apply dt_pair
      · apply dt_const
      · apply dt_var
  have preferred : Preferred Q W k t := by
    refine ⟨⟨best.1,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    intro v valid d low agreement yes
    exact best.2 v valid.1 r d smallR low valid.2 agreement yes
  exact Preferred.monotone dw preferred ⟨candidate,earlier⟩ keep

#print axioms maximize
#print axioms Preferred.monotone
#print axioms maximizeRanked
end LTF.RULES.FinitePreference
