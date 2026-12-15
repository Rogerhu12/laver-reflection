import LTF.RULES.RankTailFalseAlternative

/-! A finite maximum above a fixed lower-key assignment. The initial
window recoding supplies an actual member with the original signed
sources. Higher critical patches preserve every pinned key, so the
same finite universe yields genuine higher counterrequests. This
does not claim that the new coded table realizes a response family. -/
namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial z out q key col root rootEnv chosen : M}

def Pins (floor initial z : M) :=
  ∀ key, Patch.Low floor key →
    (Coded.Terminal z key ↔ Coded.Terminal initial key)

theorem pinsDefined (floor initial : M) : Definable (Pins floor initial (M := M)) := by
  unfold Definable Pins
  apply dp_all
  exact dp_imp (app₂ Patch.lowDefined (dt_const floor) (dt_var 0))
    (dp_iff (app₂ Coded.terminalUniform (dt_var 1) (dt_var 0))
      (app₂ Coded.terminalUniform (dt_const initial) (dt_var 0)))

def Candidate (h p s plan top bound floor initial z : M) :=
  Coded.Candidate h p s plan top bound z ∧ Pins floor initial z

theorem candidateDefined (h p s plan top bound floor initial : M) :
    Definable (Candidate h p s plan top bound floor initial (M := M)) :=
  dp_and (Coded.candidateDefined h p s plan top bound) (pinsDefined floor initial)

def Best (h p s plan top bound floor initial z : M) :=
  FinitePreference.Ranked (Candidate h p s plan top bound floor initial)
    (Coded.Observation h plan) (S bound) top z

theorem choose (member : Coded.Candidate h p s plan top bound initial) :
    ∃ out, Best h p s plan top bound floor initial out :=
  FinitePreference.maximizeRanked
    (candidateDefined h p s plan top bound floor initial)
    (Coded.observationDefined h plan)
    ⟨initial,member,fun _ _ => Iff.rfl⟩ (S bound) top

theorem Best.member (best : Best h p s plan top bound floor initial z) :
    Coded.Candidate h p s plan top bound z := best.1.1

theorem Best.pins (best : Best h p s plan top bound floor initial z) :
    Pins floor initial z := best.1.2

private theorem keyColumnBelow (small : lt col (S bound))
    (column : col = S key) : lt key bound :=
  lt_of_lt_of_le (lt_succ_self key) (lt_succ.mp (column ▸ small))

private theorem rowCongruent
    (rules : MajorWindow.Valid (Coded.Terminal z) h plan q ↔
      MajorWindow.Valid (Coded.Terminal out) h plan q)
    (keys : ∀ key, lt key bound → Coded.UniversalAt q key →
      (Coded.Terminal z key ↔ Coded.Terminal out key))
    (small : lt col (S bound)) :
    Coded.Observation h plan z (pair q col) ↔
      Coded.Observation h plan out (pair q col) := by
  constructor
  · intro yes
    apply Coded.observationAtPair.mpr
    rcases Coded.observationAtPair.mp yes with ⟨zero,valid⟩ |
      ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,rules.mp valid⟩
    · exact .inr ⟨key,column,degree,
        (keys key (keyColumnBelow small column) degree).mp truth⟩
  · intro yes
    apply Coded.observationAtPair.mpr
    rcases Coded.observationAtPair.mp yes with ⟨zero,valid⟩ |
      ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,rules.mpr valid⟩
    · exact .inr ⟨key,column,degree,
        (keys key (keyColumnBelow small column) degree).mpr truth⟩

private theorem rowMonotone
    (rules : MajorWindow.Valid (Coded.Terminal z) h plan q →
      MajorWindow.Valid (Coded.Terminal out) h plan q)
    (keys : ∀ key, lt key bound → Coded.UniversalAt q key →
      Coded.Terminal z key → Coded.Terminal out key)
    (small : lt col (S bound))
    (yes : Coded.Observation h plan z (pair q col)) :
    Coded.Observation h plan out (pair q col) := by
  apply Coded.observationAtPair.mpr
  rcases Coded.observationAtPair.mp yes with ⟨zero,valid⟩ |
    ⟨key,column,degree,truth⟩
  · exact .inl ⟨zero,rules valid⟩
  · exact .inr ⟨key,column,degree,
      keys key (keyColumnBelow small column) degree truth⟩

theorem Best.noKeyImprovement
    (best : Best h p s plan top bound floor initial z)
    (candidate : Candidate h p s plan top bound floor initial out)
    (lower : lt q top) (small : lt key bound) (degree : Coded.UniversalAt q key)
    (earlierRules : ∀ r, lt r q →
      (MajorWindow.Valid (Coded.Terminal z) h plan r ↔
        MajorWindow.Valid (Coded.Terminal out) h plan r))
    (earlierKeys : ∀ r, lt r q → ∀ key, lt key bound → Coded.UniversalAt r key →
      (Coded.Terminal z key ↔ Coded.Terminal out key))
    (keepRules : MajorWindow.Valid (Coded.Terminal z) h plan q →
      MajorWindow.Valid (Coded.Terminal out) h plan q)
    (keepKeys : ∀ key, lt key bound → Coded.UniversalAt q key →
      Coded.Terminal z key → Coded.Terminal out key)
    (old : ¬ Coded.Terminal z key) (fresh : Coded.Terminal out key) : False := by
  have agreement := FinitePreference.Ranked.monotoneRow
    (Coded.observationDefined h plan) best candidate lower
    (fun r col lowR lowCol => rowCongruent
      (earlierRules r lowR) (earlierKeys r lowR) lowCol)
    (fun col lowCol yes => rowMonotone keepRules keepKeys lowCol yes)
  have yes := (agreement (S key) (succ_lt_succ small)).mpr
    (Coded.observationKey.mpr ⟨degree,fresh⟩)
  exact old (Coded.observationKey.mp yes).2

/-- The higher patch keeps all low keys, including their false
values. The fixed source code and lower assignment are unchanged. -/
theorem Best.highRecode
    (best : Best h p s plan top bound floor initial z)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (above : lt floor q) (universal : Truncate.Universal chosen)
    (small : lt chosen bound) (safe : ¬ Windows.Source h s plan top chosen) :
    ∃ fresh, Candidate h p s plan top bound floor initial fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        WindowPatch.Terminal (Coded.Terminal z) h p plan top q chosen key := by
  obtain ⟨fresh,candidate,matching⟩ :=
    best.member.windowRecode universal small safe (r := q)
  refine ⟨fresh,⟨candidate,?_⟩,matching⟩
  intro key low
  obtain ⟨c,e,r,wf,graph,degree,room⟩ := low
  have below : lt r q := lt_of_le_of_lt room above
  have keep : Patch.Low q key := ⟨c,e,r,wf,graph,degree,.inl below⟩
  have different : key ≠ chosen := by
    intro equal
    have same := Key.measureCoincide formed origin (equal ▸ graph) rank degree
    rw [← same] at below
    exact lt_irrefl _ below
  have same : Coded.Terminal fresh key ↔ Coded.Terminal z key := by
    constructor
    · intro yes
      rcases (matching key).mp yes with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
    · exact fun old => (matching key).mpr (.inl ⟨old,.inr (.inl keep)⟩)
  exact same.trans (best.pins key ⟨c,e,r,wf,graph,degree,room⟩)

/-- The high false-alternative is proved inside the actual
low-pinned candidate universe. No unrestricted maximum is assumed. -/
theorem Best.highFalseAlternative
    (best : Best h p s plan top bound floor initial z)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen)
    (above : lt floor q) (lower : lt q top) (small : lt chosen bound)
    (denied : ¬ Coded.Terminal z chosen) :
    Windows.Source h s plan top chosen ∨
      Coded.BadTail (Coded.Terminal z) h plan q chosen := by
  by_cases negative : Windows.Source h s plan top chosen
  · exact .inl negative
  apply Or.inr
  apply Classical.byContradiction
  intro noBad
  obtain ⟨fresh,candidate,matching⟩ :=
    best.highRecode formed rank origin above universal small negative
  have same : Coded.Terminal fresh =
      WindowPatch.Terminal (Coded.Terminal z) h p plan top q chosen :=
    funext fun key => propext (matching key)
  have chosenAt : Coded.UniversalAt q chosen :=
    ⟨universal,root,rootEnv,formed,origin,rank⟩
  apply best.noKeyImprovement candidate lower small chosenAt
  · intro r earlier
    rw [same]
    exact (WindowLaws.below (h := h) (p := p) (plan := plan) (top := top)
      (Coded.terminalDefined z) formed rank origin earlier).symm
  · intro r earlier key _ represented
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    have low : Patch.Low q key := ⟨c,e,r,wf,graph,degree,.inl earlier⟩
    have different : key ≠ chosen := by
      intro equal
      have sameRank := Key.measureCoincide formed origin (equal ▸ graph) rank degree
      rw [← sameRank] at earlier
      exact lt_irrefl _ earlier
    constructor
    · exact fun yes => (matching key).mpr (.inl ⟨yes,.inr (.inl low)⟩)
    · intro yes
      rcases (matching key).mp yes with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
  · intro old
    rw [same]
    exact Coded.noBadPreserves (Coded.terminalDefined z) formed rank origin noBad old
  · intro key _ represented yes
    obtain ⟨_,c,e,wf,graph,degree⟩ := represented
    exact (matching key).mpr
      (.inl ⟨yes,.inr (.inl ⟨c,e,q,wf,graph,degree,le_refl q⟩)⟩)
  · exact denied
  · exact (matching chosen).mpr (.inr rfl)

#print axioms choose
#print axioms Best.highRecode
#print axioms Best.highFalseAlternative
end LTF.RULES.RankTail.LowPinned
