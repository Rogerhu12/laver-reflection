import LTF.RULES.RankTailLowPinned
import LTF.RULES.RankTailFiniteCut

/-! The low pinned assignment comes from the actual old maximum's
one-window recoding. Its strict lower Boolean readings are unchanged.
For a false key at or below that degree, the original maximum's
complete counterrequest transfers literally; above it, the new
restricted maximum supplies its own counterrequest. -/
namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p s plan top bound floor initial oldZ z q root rootEnv chosen key c e : M}

theorem Pins.hullRead (pinned : Pins floor initial z)
    (member : RankBoolean.Hull floor c) :
    Read (Coded.Terminal z) c e ↔ Read (Coded.Terminal initial) c e := by
  obtain ⟨output,graph⟩ := Key.total e c (num 0)
  have same : BooleanValue.Truth (Coded.Terminal z) output ↔
      BooleanValue.Truth (Coded.Terminal initial) output := by
    apply Patch.Protected.hullAgreement
      (Coded.terminalDefined z) (Coded.terminalDefined initial) _ member graph
    intro a key family leaf reading
    obtain ⟨wf,r,rank,small⟩ := family
    exact pinned key ⟨a,e,r,wf,reading,rank,.inl small⟩
  exact (Patch.readAt graph).trans (same.trans (Patch.readAt graph).symm)


/-- The pinned boundary itself is preserved, not only its strict
predecessors. Hence all existing rule observations at that degree
are retained as exact equivalences. -/
theorem Pins.hullThrough (pinned : Pins floor initial z)
    (member : RankBoolean.Hull (S floor) c) :
    Read (Coded.Terminal z) c e ↔ Read (Coded.Terminal initial) c e := by
  obtain ⟨output,graph⟩ := Key.total e c (num 0)
  have same : BooleanValue.Truth (Coded.Terminal z) output ↔
      BooleanValue.Truth (Coded.Terminal initial) output := by
    apply Patch.Protected.hullAgreement
      (Coded.terminalDefined z) (Coded.terminalDefined initial) _ member graph
    intro a key family leaf reading
    obtain ⟨wf,r,rank,small⟩ := family
    exact pinned key ⟨a,e,r,wf,reading,rank,lt_succ.mp small⟩
  exact (Patch.readAt graph).trans (same.trans (Patch.readAt graph).symm)

private theorem rulesAcross
    (agreement : ∀ c e, RankBoolean.Hull (S floor) c → (Read Q c e ↔ Read P c e))
    (room : le q floor) (old : MajorWindow.Valid P h plan q) :
    MajorWindow.Valid Q h plan q := by
  have below : lt q (S floor) := lt_of_le_of_lt room (lt_succ_self floor)
  intro c e window lookup small typed
  have before := old c e window lookup small typed
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub rank
    subst c
    have law : FiniteCut.Clause (atom 4 x a) d :=
      .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    have covered : RankBoolean.Hull (S floor) (KeyTruth.instCode x a d) :=
      RankBoolean.imply
        (RankBoolean.base ⟨RawTree.wfAllIntro x wf,q,rank,below⟩)
        (RankBoolean.mono (law.lower rank) (.inl below))
    exact (agreement _ e covered).mpr (before.1 x y a d rfl wf safe sub rank)
  · intro i a b shape wa wb fresh rank
    subst c
    have law : FiniteCut.Clause (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)
    have covered : RankBoolean.Hull (S floor) (DistGeneral.code i a b) :=
      RankBoolean.imply
        (RankBoolean.base ⟨RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb),q,rank,below⟩)
        (RankBoolean.mono (law.lower rank) (.inl below))
    exact (agreement _ e covered).mpr (before.2.1 i a b rfl wa wb fresh rank)
  · intro i a shape wf rank yes
    subst c
    have head : RankBoolean.Hull (S floor) (atom 4 i a) :=
      RankBoolean.base ⟨RawTree.wfAllIntro i wf,q,rank,below⟩
    have law : FiniteCut.Clause (atom 4 i a) a :=
      .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    have body := RankBoolean.mono (law.lower rank) (.inl below)
    exact (agreement a e body).mpr
      (before.2.2 i a rfl wf rank ((agreement _ e head).mp yes))

theorem Pins.rules (pinned : Pins floor initial z) (room : le q floor) :
    MajorWindow.Valid (Coded.Terminal z) h plan q ↔
      MajorWindow.Valid (Coded.Terminal initial) h plan q := by
  have agreement : ∀ c e, RankBoolean.Hull (S floor) c →
      (Read (Coded.Terminal z) c e ↔ Read (Coded.Terminal initial) c e) :=
    fun c e member => pinned.hullThrough member
  exact ⟨rulesAcross (fun c e member => (agreement c e member).symm) room,
    rulesAcross agreement room⟩

theorem Pins.observation {col : M} (pinned : Pins floor initial z) (room : le q floor) :
    Coded.Observation h plan z (pair q col) ↔
      Coded.Observation h plan initial (pair q col) := by
  have keys : ∀ key, Coded.UniversalAt q key →
      (Coded.Terminal z key ↔ Coded.Terminal initial key) := by
    intro key represented
    obtain ⟨_,c,e,wf,graph,rank⟩ := represented
    exact pinned key ⟨c,e,q,wf,graph,rank,room⟩
  constructor
  · intro yes
    apply Coded.observationAtPair.mpr
    rcases Coded.observationAtPair.mp yes with ⟨zero,valid⟩ |
      ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,(pinned.rules room).mp valid⟩
    · exact .inr ⟨key,column,degree,(keys key degree).mp truth⟩
  · intro yes
    apply Coded.observationAtPair.mpr
    rcases Coded.observationAtPair.mp yes with ⟨zero,valid⟩ |
      ⟨key,column,degree,truth⟩
    · exact .inl ⟨zero,(pinned.rules room).mpr valid⟩
    · exact .inr ⟨key,column,degree,(keys key degree).mpr truth⟩

theorem Pins.lowerRead (pinned : Pins floor initial z)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (formed : WF root) (rank : Degree root floor)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull floor c) :
    Read (Coded.Terminal z) c e ↔ Read (Coded.Terminal oldZ) c e := by
  have same : Coded.Terminal initial =
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen :=
    funext fun key => propext (matching key)
  have first := pinned.hullRead member (e := e)
  rw [same] at first
  exact first.trans
    (WindowPatch.lowerRead (Coded.terminalDefined oldZ) formed rank origin member)

/-- New falsehood below the pin is reflected into the original
reading by the actual recoding equation. It is not inferred for
unrestricted higher keys. -/
theorem Pins.falseBelow (pinned : Pins floor initial z)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root key) (room : le q floor)
    (denied : ¬ Coded.Terminal z key) : ¬ Coded.Terminal oldZ key := by
  have low : Patch.Low floor key := ⟨root,rootEnv,q,formed,origin,rank,room⟩
  intro old
  exact denied ((pinned key low).mpr
    ((matching key).mpr (.inl ⟨old,.inr (.inl low)⟩)))

theorem Pins.raised (pinned : Pins floor initial z)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (formed : WF root) (rank : Degree root floor)
    (origin : Key.Graph (num 0) rootEnv root chosen) :
    Coded.Terminal z chosen := by
  exact (pinned chosen ⟨root,rootEnv,floor,formed,origin,rank,le_refl floor⟩).mpr
    ((matching chosen).mpr (.inr rfl))

/-- The exact three raw counterrequest alternatives transfer
below the pin. No head-true premise is added or used. -/
theorem badTailAcross
    (agreement : ∀ c e, RankBoolean.Hull floor c → (Read Q c e ↔ Read P c e))
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root key) (room : le q floor)
    (bad : Coded.BadTail P h plan q key) : Coded.BadTail Q h plan q key := by
  have sameRank {code env : M} (graph : Key.Graph (num 0) env code key) :
      Degree code q := by
    obtain ⟨r,actual⟩ := KeyDegree.total code
    have same := Key.measureCoincide formed origin graph rank actual
    exact same.symm ▸ actual
  rcases bad with ⟨x,y,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,no⟩ |
    ⟨i,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,condition,no⟩ |
    ⟨i,a,env,window,lookup,small,typed,wf,graph,no⟩
  · have law : FiniteCut.Clause (atom 4 x a) d :=
      .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    have covered := RankBoolean.mono (law.lower (sameRank graph)) room
    exact .inl ⟨x,y,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,
      fun yes => no ((agreement d env covered).mp yes)⟩
  · have law : FiniteCut.Clause (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)
    have covered := RankBoolean.mono (law.lower (sameRank graph)) room
    have children := RankBoolean.implication covered
    exact .inr (.inl
      ⟨i,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,
        (agreement a env children.1).mpr condition,
        fun yes => no ((agreement (atom 4 i b) env children.2).mp yes)⟩)
  · have law : FiniteCut.Clause (atom 4 i a) a :=
      .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    have covered := RankBoolean.mono (law.lower (sameRank graph)) room
    exact .inr (.inr ⟨i,a,env,window,lookup,small,typed,wf,graph,
      fun yes => no ((agreement a env covered).mp yes)⟩)

/-- All false keys now have genuine counterrequests in the one
new reading. The two maxima are used in disjoint rank ranges,
with explicit truth transfer at their boundary. -/
theorem Best.falseAlternative {selectedRoot selectedEnv : M}
    (best : Best h p s plan top bound floor initial z)
    (original : Coded.Best h p s plan top bound oldZ)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (selectedWF : WF selectedRoot) (selectedRank : Degree selectedRoot floor)
    (selectedGraph : Key.Graph (num 0) selectedEnv selectedRoot chosen)
    (formed : WF root) (rank : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root key)
    (universal : Truncate.Universal key)
    (lower : lt q top) (small : lt key bound)
    (denied : ¬ Coded.Terminal z key) :
    Windows.Source h s plan top key ∨ Coded.BadTail (Coded.Terminal z) h plan q key := by
  by_cases above : lt floor q
  · exact best.highFalseAlternative formed rank origin universal above lower small denied
  have room : le q floor := le_of_not_lt above
  have oldDenied := best.pins.falseBelow matching formed rank origin room denied
  rcases original.falseAlternative formed rank origin universal lower small oldDenied with
    negative | bad
  · exact .inl negative
  · exact .inr (badTailAcross
      (fun c e member => best.pins.lowerRead matching
        selectedWF selectedRank selectedGraph member)
      formed rank origin room bad)

/-- Construct the initial recoding and the restricted finite
maximum. The original chosen key is true, all strict-lower Boolean
readings are fixed, and the original signed-source candidate is
retained. No response-family membership is postulated. -/
theorem chooseWindow
    (original : Coded.Best h p s plan top bound oldZ)
    (formed : WF root) (rank : Degree root floor)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (universal : Truncate.Universal chosen) (small : lt chosen bound)
    (safe : ¬ Windows.Source h s plan top chosen) :
    ∃ initial z,
      (∀ key, Coded.Terminal initial key ↔
        WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key) ∧
      Best h p s plan top bound floor initial z ∧ Coded.Terminal z chosen ∧
      (∀ c e, RankBoolean.Hull floor c →
        (Read (Coded.Terminal z) c e ↔ Read (Coded.Terminal oldZ) c e)) := by
  obtain ⟨initial,candidate,matching⟩ :=
    original.member.windowRecode universal small safe (r := floor)
  obtain ⟨z,best⟩ := choose (floor := floor) candidate
  exact ⟨initial,z,matching,best,best.pins.raised matching formed rank origin,
    fun c e member => best.pins.lowerRead matching formed rank origin member⟩

#print axioms Pins.hullRead
#print axioms Pins.hullThrough
#print axioms Pins.observation
#print axioms Pins.falseBelow
#print axioms badTailAcross
#print axioms Best.falseAlternative
#print axioms chooseWindow
end LTF.RULES.RankTail.LowPinned
