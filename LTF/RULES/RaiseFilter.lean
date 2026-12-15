import LTF.RULES.SeedRank
import LTF.RULES.RaisedSeed

/-! Repair one concrete second-binder row in an inhabited table.
The rebuilt table retains the whole first-binder distribution family,
its raw instantiations, all equality substitutions and the old support.
The chosen second-binder head and all its safe instances are true.
Every lower-degree Boolean request is preserved. -/
namespace LTF.RULES.RaiseFilter
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e a b c chosen k t u p s r y d : M}

theorem fromTarget (laws : Free.Laws k u) (target : bit u (atom 4 j b))
    (small : lt (DistGeneral.code j a b) k) : bit u (DistGeneral.code j a b) := by
  have inner : lt (atom 3 a (atom 4 j b)) k :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b))) small
  exact ((laws _ small (atom 4 j (atom 3 a b))).2 (atom 3 a (atom 4 j b)) rfl).mpr
    (fun _ => ((laws _ inner a).2 (atom 4 j b) rfl).mpr (fun _ => target))

theorem chosenBit (newTable : SeedFilter.Table
      (BinderRaise.Seed h i e k t chosen) h i e k u)
    (different : j ≠ i) (wb : WF b)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (small : lt (atom 4 j b) k) : bit u (atom 4 j b) := by
  have leaf : Free.Leaf (atom 4 j b) := ⟨j,b,.inr (.inr rfl)⟩
  have outside : ¬ BinderEval.Own i (atom 4 j b) := by
    rintro ⟨c,equal⟩
    exact different (pair_inj (pair_inj equal).2).1
  apply (newTable.2.1 _ small (BooleanValue.leafTerminal leaf) outside).mpr
  exact .inl ⟨RawTree.wfAllIntro j wb,chosen,target,
    BinderRaise.chosenTrue (Key.leaf target leaf)⟩

theorem lowAgreement (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (member : RankBoolean.Hull r c) (small : lt c k) (f : M) :
    GenericBinder.Eval (BinderRaise.Seed h i e k t chosen) i u f c ↔
      BinderEval.Eval h i t f c := by
  apply SeedRank.agree (BinderRaise.seedDefined h i e k t chosen)
    table newTable (r := r) ?_ member small
  intro c f family leaf other
  exact SeedRank.raisedOther (RawTree.wfAllIntro j wb) degree target family leaf other

theorem chosenInstantiation (table : BinderFilter.Table h i e k t)
    (newTable : SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u)
    (admitted : Assignment.Admissible (names h) e)
    (wb : WF b) (degree : KeyDegree.Degree (atom 4 j b) r)
    (target : Key.Graph (num 0) e (atom 4 j b) chosen)
    (body : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
      BinderGlobal.Read h i e k t b f)
    (safe : Safe j y b) (run : Subst j y b d)
    (small : lt (KeyTruth.instCode j b d) k) : bit u (KeyTruth.instCode j b d) := by
  have resultSmall : lt d k := lt_trans (Choice.rightSmall 3 (atom 4 j b) d) small
  obtain ⟨z,read⟩ := Diagonal.existsLookup e y
  obtain ⟨f,change⟩ := Assignment.replaceName j z e
  have yes := body z (admitted y z read) f change
  obtain ⟨bodyKey,bodyGraph⟩ := Key.total f b (num 0)
  obtain ⟨resultKey,resultGraph⟩ := Key.total e d (num 0)
  have equal := Key.substituted wb safe run ⟨z,read,change⟩ bodyGraph resultGraph
  have bodyTruth := (BinderGlobal.readAt bodyGraph).mp yes
  have resultRead : BinderGlobal.Read h i e k t d e := by
    apply (BinderGlobal.readAt resultGraph).mpr
    exact equal ▸ bodyTruth
  have formed := RawTree.substWF wb run
  obtain ⟨s,resultDegree⟩ := KeyDegree.total d
  have family : RankSlice.Family r d :=
    ⟨formed,s,resultDegree,KeyDegree.substitutedBelow wb safe run degree resultDegree⟩
  have previous := (BinderGlobal.atRoot table admitted formed resultSmall).mp resultRead
  have keep := (newTable.read resultSmall).trans
    ((lowAgreement table newTable wb degree target (RankBoolean.base family)
      resultSmall e).trans (table.read resultSmall).symm)
  exact ((newTable.1 _ small (atom 4 j b)).2 d rfl).mpr (fun _ => keep.mpr previous)

theorem restore (table : BinderFilter.Table h i e k t)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (different : j ≠ i) (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (DistGeneral.code j a b) k)
    (major : bit t (atom 4 j (atom 3 a b))) (premise : bit t a) :
    ∃ chosen r u : M,
      Key.Graph (num 0) e (atom 4 j b) chosen ∧
      KeyDegree.Degree (atom 4 j b) r ∧
      SeedFilter.Table (BinderRaise.Seed h i e k t chosen) h i e k u ∧
      Free.Compatible p s k e u ∧
      BinderDistribution.SelfLaw i k u ∧ BinderDistribution.DistLaw i k u ∧
      BinderRules.InstLaw i k u ∧ EqualityCompletion.Law k u ∧
      bit u (atom 4 j b) ∧
      (∀ a, lt (DistGeneral.code j a b) k → bit u (DistGeneral.code j a b)) ∧
      (∀ y d, Safe j y b → Subst j y b d →
        lt (KeyTruth.instCode j b d) k → bit u (KeyTruth.instCode j b d)) ∧
      (∀ c f, RankBoolean.Hull r c → lt c k →
        (GenericBinder.Eval (BinderRaise.Seed h i e k t chosen) i u f c ↔
          BinderEval.Eval h i t f c)) := by
  obtain ⟨chosen,target⟩ := Key.total e (atom 4 j b) (num 0)
  obtain ⟨r,degree⟩ := KeyDegree.total (atom 4 j b)
  obtain ⟨u,newTable,compatible,self,dist,inst,equality⟩ :=
    RaisedSeed.fromRule table admitted wa wb absent small major premise target old k
  have innerSmall : lt (atom 3 a (atom 4 j b)) k :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b))) small
  have targetSmall : lt (atom 4 j b) k :=
    lt_trans (Choice.rightSmall 3 a (atom 4 j b)) innerSmall
  have trueTarget := chosenBit newTable different wb target targetSmall
  have body := (BinderRepair.fromBits table admitted wa wb absent small major premise).1
  exact ⟨chosen,r,u,target,degree,newTable,compatible,self,dist,inst,equality,
    trueTarget,
    fun a low => fromTarget newTable.1 trueTarget low,
    fun y d safe run low => chosenInstantiation table newTable admitted wb degree target
      body safe run low,
    fun c f member low => lowAgreement table newTable wb degree target member low f⟩

#print axioms chosenBit
#print axioms lowAgreement
#print axioms chosenInstantiation
#print axioms restore
end LTF.RULES.RaiseFilter
