import LTF.RULES.BinderMixed

/-! A finite fixed-binder table extends to one global Boolean key
reading. Representatives may use every admissible assignment agreeing
away from the fixed binder. That closure retains all own-binder
instances, while old origins supply every other universal leaf.
No reverse universal law or generalization is asserted. -/
namespace LTF.RULES.BinderGlobal
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open DistFresh (Except)
open BinderEval
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e f g a b c d key k t p s z : M}

def Represented (h i e k key : M) :=
  ∃ c f, lt c k ∧ WF c ∧ Except i e f ∧
    Assignment.Admissible (names h) f ∧ Key.Graph (num 0) f c key

def Chosen (h i e k t key : M) :=
  ∃ c f, lt c k ∧ WF c ∧ Except i e f ∧
    Assignment.Admissible (names h) f ∧ Key.Graph (num 0) f c key ∧ Eval h i t f c

def Terminal (h i e k t key : M) :=
  Chosen h i e k t key ∨
    (¬ Represented h i e k key ∧ OldKeyReading.Origin h key)

theorem exceptDefined (i e : M) : Definable (Except i e) := by
  unfold Definable DistFresh.Except
  apply dp_all
  apply dp_imp
  · apply dp_not
    apply dp_eq
    · apply dt_var
    · apply dt_const
  apply dp_all
  apply dp_iff
  · apply Assignment.dpLookup
    · apply dt_const
    · apply dt_var
    · apply dt_var
  · apply Assignment.dpLookup
    · apply dt_var
    · apply dt_var
    · apply dt_var

theorem representedDefined (h i e k : M) : Definable (Represented h i e k) := by
  unfold Definable Represented
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  apply dp_and
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_and
  · apply app₁ (exceptDefined i e)
    apply dt_var
  apply dp_and
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply app₄ Key.defGraph
  · apply dt_const
  · apply dt_var
  · apply dt_var
  · apply dt_var

theorem chosenDefined (h i e k t : M) : Definable (Chosen h i e k t) := by
  unfold Definable Chosen
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply dp_lt
    · apply dt_var
    · apply dt_const
  apply dp_and
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_and
  · apply app₁ (exceptDefined i e)
    apply dt_var
  apply dp_and
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  apply app₄ (evalDefined h)
  · apply dt_const
  · apply dt_const
  · apply dt_var
  · apply dt_var

theorem terminalDefined (h i e k t : M) : Definable (Terminal h i e k t) := by
  unfold Definable Terminal
  apply dp_or
  · apply app₁ (chosenDefined h i e k t)
    apply dt_var
  apply dp_and
  · apply dp_not
    apply app₁ (representedDefined h i e k)
    apply dt_var
  apply app₁ (OldKeyReading.originDefined h)
  apply dt_var

def Truth (h i e k t key : M) := BooleanValue.Truth (Terminal h i e k t) key

theorem truthDefined (h i e k t : M) : Definable (Truth h i e k t) :=
  BooleanValue.truthDef (terminalDefined h i e k t)

theorem truthLeaf (leaf : Free.Leaf key) :
    Truth h i e k t key ↔ Terminal h i e k t key :=
  BooleanValue.truthLeaf (terminalDefined h i e k t) leaf

theorem atRepresentative (table : Table h i e k t)
    (wc : WF c) (small : lt c k) (same : Except i e g)
    (admitted : Assignment.Admissible (names h) g)
    (graph : Key.Graph (num 0) g c key) :
    Terminal h i e k t key ↔ Eval h i t g c := by
  constructor
  · rintro (⟨d,f,low,wd,related,_,other,yes⟩ | ⟨missing,_⟩)
    · exact (BinderAlignment.sameKey table wd wc low small related same other graph).mp yes
    · exact (missing ⟨c,g,small,wc,same,admitted,graph⟩).elim
  · exact fun yes => .inl ⟨c,g,small,wc,same,admitted,graph,yes⟩

theorem targetRead (table : Table h i e k t)
    (wc : WF c) (small : lt c k) (same : Except i e g)
    (admitted : Assignment.Admissible (names h) g)
    (graph : Key.Graph (num 0) g c key) :
    Truth h i e k t key ↔ Eval h i t g c := by
  let R := fun c => ∀ key, WF c → lt c k → Key.Graph (num 0) g c key →
    (Truth h i e k t key ↔ Eval h i t g c)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · apply app₁ NormImages.wfDefined
      apply dt_var
    apply dp_imp
    · apply dp_lt
      · apply dt_var
      · apply dt_const
    apply dp_imp
    · apply app₄ Key.defGraph
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_iff
    · apply app₁ (truthDefined h i e k t)
      apply dt_var
    apply app₄ (evalDefined h)
    · apply dt_const
    · apply dt_const
    · apply dt_const
    · apply dt_var
  suffices R c from this key wc small graph
  apply strong_induction_on c dp
  intro c ih key wc small graph
  have atLeaf (leaf : Free.Leaf c) : Truth h i e k t key ↔ Eval h i t g c :=
    (truthLeaf (Key.leaf graph leaf)).trans
      (atRepresentative table wc small same admitted graph)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases wc
  rcases kind with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined h i e k t) q).trans
      ((not_congr (ih a (Choice.negSmall a) q wa
        (lt_trans (Choice.negSmall a) small) child)).trans (evalNeg a).symm)
  · obtain ⟨q,r,rfl,left,right⟩ := graph.imp
    exact (BooleanValue.truthImplication (terminalDefined h i e k t) q r).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) q wa
          (lt_trans (Choice.leftSmall 3 a b) small) left)
        (ih b (Choice.rightSmall 3 a b) r wb
          (lt_trans (Choice.rightSmall 3 a b) small) right)).trans (evalImp a b).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem completeSource (table : Table h i e k t)
    (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) f) (n : M) :
    ∃ w, Free.Compatible p s n f w ∧
      ∀ c key, lt c n → WF c → Key.Graph (num 0) f c key →
        (bit w c ↔ Truth h i e k t key) := by
  obtain ⟨bound,low⟩ := CodeMap.bounded (Key.defined (num 0) f)
    (Key.morphism (num 0) f) n
  obtain ⟨v,vt⟩ := BooleanValue.complete (terminalDefined h i e k t) bound
  have asserted (c key : M) (small : lt c n) (wc : WF c) (leaf : Free.Leaf c)
      (graph : Key.Graph (num 0) f c key) :
      (mark p c f → bit v key) ∧ (mark s c f → ¬ bit v key) := by
    have read := (vt.read (low c key small graph)).trans
      (truthLeaf (Key.leaf graph leaf))
    constructor
    · intro hit
      have yes := live.positive (Free.byPositive hit)
      apply read.mpr
      by_cases represented : Represented h i e k key
      · obtain ⟨a,g,lower,wa,same,valid,other⟩ := represented
        exact .inl ⟨a,g,lower,wa,same,valid,other,
          (BinderMixed.sound table wa wc lower same valid admitted other graph).1 yes⟩
      · exact .inr ⟨represented,⟨c,f,wc,admitted,graph,yes⟩⟩
    · intro hit bitAt
      have no := live.negative (Free.byNegative hit)
      rcases read.mp bitAt with ⟨a,g,lower,wa,same,valid,other,yes⟩ | ⟨_,origin⟩
      · exact (BinderMixed.sound table wa wc lower same valid admitted other graph).2 no yes
      · exact OldKeyReading.negativeLeaf wc admitted graph leaf no
          ((OldKeyReading.truthLeaf (Key.leaf graph leaf)).mpr origin)
  obtain ⟨w,compatible,reads⟩ := CodeMap.pullFamily
    (Key.defined (num 0) f) NormImages.wfDefined (Key.morphism (num 0) f)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun c key small _ graph => low c key small graph) vt.1 asserted
  exact ⟨w,compatible,fun c key small wc graph =>
    (reads c key small wc graph).trans (vt.read (low c key small graph))⟩

theorem signs (table : Table h i e k t)
    (wf : WF c) (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f c key) :
    (Free.Positive (names h) (chart selector) c f → Truth h i e k t key) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Truth h i e k t key) := by
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp yes
    obtain ⟨w,compatible,reads⟩ := completeSource table live admitted (S c)
    exact (reads c key (lt_succ_self c) wf graph).mp ((forced w compatible).mpr trivial)
  · intro no yes
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp no
    obtain ⟨w,compatible,reads⟩ := completeSource table live admitted (S c)
    exact (forced w compatible).mp ((reads c key (lt_succ_self c) wf graph).mpr yes)

def Read (h i e k t c f : M) :=
  ∃ key, Key.Graph (num 0) f c key ∧ Truth h i e k t key

theorem readAt (graph : Key.Graph (num 0) f c key) :
    Read h i e k t c f ↔ Truth h i e k t key := by
  constructor
  · rintro ⟨q,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

private theorem originInstance (table : Table h i e k t) (wf : WF a)
    (graph : Key.Graph (num 0) f (atom 4 j a) key)
    (origin : OldKeyReading.Origin h key)
    (domain : names h z) (step : Assignment.Change f j z g) :
    Read h i e k t a g := by
  obtain ⟨c,v,wc,valid,other,positive⟩ := origin
  obtain ⟨scope,bodyKey,rfl,adds,body⟩ := graph.all
  obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
  obtain ⟨v',change⟩ := Assignment.replaceName j z v
  have positiveBody := Free.instantiate positive domain change
  obtain ⟨r,leftGraph⟩ := Key.total g a (num 0)
  obtain ⟨q,rightGraph⟩ := Key.total v' b (num 0)
  have equal := Key.release wf adds step change body moved leftGraph rightGraph
  have trueBody := (signs table (NormImages.wfAll wc)
    (Assignment.preserves valid domain change) rightGraph).1 positiveBody
  refine ⟨r,leftGraph,?_⟩
  rwa [equal]

/-- Closing the representative class under updates at the own binder
makes forward universal evaluation hold globally, for every binder.
This does not assert the converse. -/
theorem universal (table : Table h i e k t) (wf : WF a)
    (source : Read h i e k t (atom 4 j a) f)
    (domain : names h z) (step : Assignment.Change f j z g) :
    Read h i e k t a g := by
  obtain ⟨key,graph,yes⟩ := source
  have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
  rcases (truthLeaf (Key.leaf graph leaf)).mp yes with
    ⟨c,v,small,wc,same,valid,other,eval⟩ | ⟨_,origin⟩
  · obtain ⟨scope,bodyKey,rfl,adds,body⟩ := graph.all
    obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
    have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
    by_cases own : j = i
    · subst j
      have every := (table.2.2.1 b small).mp ((evalOwn ⟨b,rfl⟩).mp eval)
      obtain ⟨v',change⟩ := Assignment.replaceName i z v
      have related : Except i e v' :=
        fun q ne y => (same q ne y).trans (SubstitutionEnv.away change ne).symm
      have valid' := Assignment.preserves valid domain change
      obtain ⟨r,leftGraph⟩ := Key.total g a (num 0)
      obtain ⟨q,rightGraph⟩ := Key.total v' b (num 0)
      have equal := Key.release wf adds step change body moved leftGraph rightGraph
      have trueBody := (targetRead table (NormImages.wfAll wc)
        (lt_trans (Choice.rightSmall 4 i b) small) related valid' rightGraph).mpr
        (every v' related valid')
      refine ⟨r,leftGraph,?_⟩
      rwa [equal]
    · have notOwn : ¬ Own i (atom 4 j b) := by
        rintro ⟨d,equal⟩
        exact own (pair_inj (pair_inj equal).2).1
      have seed := (evalOther ⟨j,b,.inr (.inr rfl)⟩ notOwn).mp eval
      have trueOld := (BinderAlignment.seedKey wc other).mp seed
      have origin := (OldKeyReading.truthLeaf (Key.leaf other
        ⟨j,b,.inr (.inr rfl)⟩)).mp trueOld
      exact originInstance table wf graph origin domain step
  · exact originInstance table wf graph origin domain step

theorem atRoot (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wf : WF c) (small : lt c k) :
    Read h i e k t c e ↔ bit t c := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact (readAt graph).trans
    ((targetRead table wf small (exceptRefl i e) admitted graph).trans (table.read small).symm)

#print axioms targetRead
#print axioms completeSource
#print axioms signs
#print axioms universal
#print axioms atRoot
end LTF.RULES.BinderGlobal
