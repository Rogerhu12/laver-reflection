import LTF.RULES.RaiseFilter
import LTF.RULES.SeedOrigin

/-! The repaired table retains every binder's raw instantiation and
self law. Old-origin heads use mixed source/target soundness. A newly
raised head uses the unchanged strictly lower-degree body, including
all its aliases and actual safe substitution outputs. -/
namespace LTF.RULES.RaisedAllInst
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j x y e f a b d chosen key k t u r p s z : M}

theorem chosenValue (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (admitted : Assignment.Admissible (names h) e)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      BinderGlobal.Read h i e k t b f)
    (wf : WF a) (resultWF : WF d) (small : lt d k)
    (head : Key.Graph (num 0) e (atom 4 x a) chosen)
    (domain : names h z) (step : Assignment.Change e x z f)
    (bodyGraph : Key.Graph (num 0) f a key)
    (resultGraph : Key.Graph (num 0) e d key) : bit u d := by
  obtain ⟨scope,bodyKey,rfl,adds,rootBody⟩ := target.all
  obtain ⟨a',scope',equal,adds',otherBody⟩ := head.outputAll
  have sameBinder : x = j := (pair_inj (pair_inj equal).2).1
  have sameBody : a = a' := (pair_inj (pair_inj (pair_inj equal).2).2).1
  subst x a'
  have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
  obtain ⟨q,rootGraph⟩ := Key.total f b (num 0)
  have equalKey := Key.release wb adds step step rootBody moved rootGraph bodyGraph
  have yes := body z domain f step
  have value := (BinderGlobal.readAt rootGraph).mp yes
  have resultRead : BinderGlobal.Read h i e k t d e :=
    (BinderGlobal.readAt resultGraph).mpr (equalKey ▸ value)
  obtain ⟨s,bodyDegree⟩ := KeyDegree.total b
  obtain ⟨v,resultDegree⟩ := KeyDegree.total d
  have sameDegree := Key.measureCoincide wb rootGraph
    (equalKey.symm ▸ resultGraph) bodyDegree resultDegree
  have lower : lt v r := by
    rw [← sameDegree]
    exact KeyDegree.forallBody wb degree bodyDegree
  have family : RankSlice.Family r d := ⟨resultWF,v,resultDegree,lower⟩
  have previous := (BinderGlobal.atRoot table admitted resultWF small).mp resultRead
  have keep := (newTable.read small).trans
    ((RaiseFilter.lowAgreement table newTable wb degree target
      (RankBoolean.base family) small e).trans (table.read small).symm)
  exact keep.mpr previous

theorem atValue (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (admitted : Assignment.Admissible (names h) e)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      BinderGlobal.Read h i e k t b f)
    (wf : WF a) (resultWF : WF d)
    (headSmall : lt (atom 4 x a) k) (small : lt d k)
    (yes : bit u (atom 4 x a)) (domain : names h z)
    (step : Assignment.Change e x z f)
    (bodyGraph : Key.Graph (num 0) f a key)
    (resultGraph : Key.Graph (num 0) e d key) : bit u d := by
  have defined := BinderRaise.seedDefined h i e k t chosen
  have correct := RaisedSeed.correct table excluded
  have stable := RaisedSeed.invariant h i e k t chosen
  by_cases own : x = i
  · subst x
    have admittedF := Assignment.preserves admitted domain step
    have bodyValue := (newTable.2.2.1 a headSmall).mp yes f
      (BinderEval.exceptOfChange step) admittedF
    have matched := SeedAlignment.sameKey defined stable newTable wf resultWF
      (lt_trans (Choice.rightSmall 4 i a) headSmall) small
      (BinderEval.exceptOfChange step) (BinderEval.exceptRefl i e)
      bodyGraph resultGraph
    exact (newTable.read small).mpr (matched.mp bodyValue)
  · have outside : ¬ BinderEval.Own i (atom 4 x a) := by
      rintro ⟨c,equal⟩
      exact own (pair_inj (pair_inj equal).2).1
    have leaf : Free.Leaf (atom 4 x a) := ⟨x,a,.inr (.inr rfl)⟩
    have seedValue := (GenericBinder.evalOther defined leaf outside).mp
      ((newTable.read headSmall).mp yes)
    have headRead : BinderRaise.Read h i e k t chosen (atom 4 x a) e := by
      rcases seedValue with ⟨_,value⟩ | ⟨bad,_⟩
      · exact value
      · exact (bad (RawTree.wfAllIntro x wf)).elim
    obtain ⟨headKey,headGraph⟩ := Key.total e (atom 4 x a) (num 0)
    have headValue := (BinderRaise.readAt headGraph).mp headRead
    rcases (BinderRaise.truthLeaf (Key.leaf headGraph leaf)).mp headValue with old | equal
    · have oldValue := (BinderGlobal.truthLeaf (Key.leaf headGraph leaf)).mpr old
      have oldTruth := (SeedRank.globalOther leaf outside headGraph).mp oldValue
      have origin := (OldKeyReading.truthLeaf (Key.leaf headGraph leaf)).mp oldTruth
      exact SeedOrigin.atValue defined correct stable newTable admitted wf resultWF small
        headGraph origin domain step bodyGraph resultGraph
    · exact chosenValue table newTable admitted wb degree target body wf resultWF small
        (equal ▸ headGraph) domain step bodyGraph resultGraph

theorem instantiation (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (admitted : Assignment.Admissible (names h) e)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      BinderGlobal.Read h i e k t b f)
    (wf : WF a) (safe : Safe x y a) (run : Subst x y a d)
    (small : lt (KeyTruth.instCode x a d) k) : bit u (KeyTruth.instCode x a d) := by
  have headSmall : lt (atom 4 x a) k := lt_trans (Choice.leftSmall 3 (atom 4 x a) d) small
  have resultSmall : lt d k := lt_trans (Choice.rightSmall 3 (atom 4 x a) d) small
  apply ((newTable.1 _ small (atom 4 x a)).2 d rfl).mpr
  intro yes
  obtain ⟨z,read⟩ := Diagonal.existsLookup e y
  obtain ⟨f,step⟩ := Assignment.replaceName x z e
  obtain ⟨p,left⟩ := Key.total f a (num 0)
  obtain ⟨q,right⟩ := Key.total e d (num 0)
  have same := Key.substituted wf safe run ⟨z,read,step⟩ left right
  rw [← same] at right
  exact atValue table newTable excluded admitted wb degree target body wf
    (RawTree.substWF wf run) headSmall resultSmall yes (admitted y z read) step left right

theorem self (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (admitted : Assignment.Admissible (names h) e)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      BinderGlobal.Read h i e k t b f)
    (small : lt (atom 4 x a) k) (yes : bit u (atom 4 x a)) : bit u a := by
  have childSmall : lt a k := lt_trans (Choice.rightSmall 4 x a) small
  obtain ⟨z,read⟩ := Diagonal.existsLookup e x
  have unchanged : Assignment.Change e x z e := ⟨read,fun _ _ _ hit => hit⟩
  by_cases wf : WF a
  · obtain ⟨key,graph⟩ := Key.total e a (num 0)
    exact atValue table newTable excluded admitted wb degree target body wf wf
      small childSmall yes (admitted x z read) unchanged graph graph
  by_cases own : x = i
  · subst x
    exact SeedDistribution.self newTable admitted small yes
  have outside : ¬ BinderEval.Own i (atom 4 x a) := by
    rintro ⟨c,equal⟩
    exact own (pair_inj (pair_inj equal).2).1
  have defined := BinderRaise.seedDefined h i e k t chosen
  have correct := RaisedSeed.correct table excluded
  have seeded := (GenericBinder.evalOther defined ⟨x,a,.inr (.inr rfl)⟩ outside).mp
    ((newTable.read small).mp yes)
  rcases seeded with ⟨formed,_⟩ | ⟨_,positive⟩
  · exact (wf (NormImages.wfAll formed)).elim
  · have positiveBody := Free.instantiate positive (admitted x z read) unchanged
    exact (newTable.read childSmall).mpr
      ((GenericBinder.sound defined correct newTable.2.2.2 childSmall
        (BinderEval.exceptRefl i e) admitted).1 positiveBody)

theorem repair (table : BinderFilter.Table h i e k t)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (different : j ≠ i) (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (DistGeneral.code j a b) k)
    (major : bit t (atom 4 j (atom 3 a b))) (premise : bit t a) :
    ∃ chosen r u : M,
      Key.Graph (num 0) e (atom 4 j b) chosen ∧ KeyDegree.Degree (atom 4 j b) r ∧
      SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u ∧
      Free.Compatible p s k e u ∧
      (∀ x, BinderDistribution.SelfLaw x k u) ∧ KeyTruth.InstLaw k u ∧
      BinderDistribution.DistLaw i k u ∧ EqualityCompletion.Law k u ∧
      bit u (atom 4 j b) ∧
      (∀ a, lt (DistGeneral.code j a b) k → bit u (DistGeneral.code j a b)) ∧
      (∀ c f, RankBoolean.Hull r c → lt c k →
        (GenericBinder.Eval (BinderRaise.Seed h i e k t chosen) i u f c ↔
          BinderEval.Eval h i t f c)) := by
  obtain ⟨chosen,r,u,target,degree,newTable,compatible,_,dist,_,equality,
    trueTarget,allRows,_,kept⟩ :=
    RaiseFilter.restore table old admitted different wa wb absent small major premise
  have facts := BinderRepair.fromBits table admitted wa wb absent small major premise
  have excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f :=
    fun c f wf valid graph => facts.2 c f chosen wf valid target graph
  exact ⟨chosen,r,u,target,degree,newTable,compatible,
    fun _ _ low yes => self table newTable excluded admitted wb degree target facts.1 low yes,
    fun _ _ _ _ low wf safe run => instantiation table newTable excluded admitted wb degree
      target facts.1 wf safe run low,
    dist,equality,trueTarget,allRows,kept⟩

#print axioms chosenValue
#print axioms atValue
#print axioms instantiation
#print axioms self
#print axioms repair
end LTF.RULES.RaisedAllInst
