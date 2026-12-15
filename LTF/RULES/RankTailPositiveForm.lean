import LTF.RULES.RankTailUniversalPrefix

/-! Internally finite positive formulas: quantifier-free leaves,
universal binders, conjunction and disjunction. Quantified subformulas
never occur negatively. Boolean selection uses a genuine continuation
of the same family and retains its entire old prefix. -/
namespace LTF.RULES.RankTail.PositiveForm
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h ceiling seedP seedS k old c a b e nodes other p s cut row table : M}
variable {F : M → M → Prop}

def andCode (a b : M) := negCode (atom 3 a (negCode b))
def orCode (a b : M) := atom 3 (negCode a) b

theorem andSmall (a b : M) : lt a (andCode a b) ∧ lt b (andCode a b) :=
  ⟨lt_trans (Choice.leftSmall 3 a (negCode b))
      (Choice.negSmall (atom 3 a (negCode b))),
    lt_trans (Choice.negSmall b)
      (lt_trans (Choice.rightSmall 3 a (negCode b))
        (Choice.negSmall (atom 3 a (negCode b))))⟩

theorem orSmall (a b : M) : lt a (orCode a b) ∧ lt b (orCode a b) :=
  ⟨lt_trans (Choice.negSmall a) (Choice.leftSmall 3 (negCode a) b),
    Choice.rightSmall 3 (negCode a) b⟩

def Rule (nodes c : M) :=
  QuantifierFree.Form c ∨
    (∃ i a, c = atom 4 i a ∧ mark nodes a (num 0)) ∨
    (∃ a b, c = andCode a b ∧ mark nodes a (num 0) ∧ mark nodes b (num 0)) ∨
    ∃ a b, c = orCode a b ∧ mark nodes a (num 0) ∧ mark nodes b (num 0)

def Closed (nodes : M) := ∀ c, mark nodes c (num 0) → Rule nodes c
def Form (c : M) := ∃ nodes, mark nodes c (num 0) ∧ Closed nodes

theorem defined : Definable (Form (M := M)) := by
  unfold Definable Form Closed Rule andCode orCode negCode atom
  repeat' first
    | apply app₁ QuantifierFree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Rule.mono (source : Rule nodes c)
    (keep : ∀ d, mark nodes d (num 0) → mark other d (num 0)) :
    Rule other c := by
  rcases source with qf | ⟨i,a,shape,child⟩ |
    ⟨a,b,shape,left,right⟩ | ⟨a,b,shape,left,right⟩
  · exact .inl qf
  · exact .inr (.inl ⟨i,a,shape,keep a child⟩)
  · exact .inr (.inr (.inl ⟨a,b,shape,keep a left,keep b right⟩))
  · exact .inr (.inr (.inr ⟨a,b,shape,keep a left,keep b right⟩))

theorem record (closed : Closed nodes) (source : Rule nodes c) : Form c := by
  obtain ⟨one,singleton⟩ := Diagonal.singleton c (num 0)
  obtain ⟨out,joined⟩ := Join.combine nodes one
  have keep : ∀ d, mark nodes d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inl hit)
  refine ⟨out,(joined c (num 0)).mpr
    (.inr ((singleton c (num 0)).mpr ⟨rfl,rfl⟩)),?_⟩
  intro d hit
  rcases (joined d (num 0)).mp hit with before | added
  · exact (closed d before).mono keep
  · obtain ⟨rfl,_⟩ := (singleton d (num 0)).mp added
    exact source.mono keep

theorem ofQuantifierFree (member : QuantifierFree.Form c) : Form c :=
  record (nodes := num 0)
    (fun _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim) (.inl member)

theorem universal (i : M) (member : Form c) : Form (atom 4 i c) := by
  obtain ⟨nodes,hit,closed⟩ := member
  exact record closed (.inr (.inl ⟨i,c,rfl,hit⟩))

private theorem combine (left : Form a) (right : Form b) :
    ∃ nodes, Closed nodes ∧ mark nodes a (num 0) ∧ mark nodes b (num 0) := by
  obtain ⟨u,left,first⟩ := left
  obtain ⟨v,right,second⟩ := right
  obtain ⟨out,joined⟩ := Join.combine u v
  have keepU : ∀ d, mark u d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inl hit)
  have keepV : ∀ d, mark v d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inr hit)
  refine ⟨out,?_,keepU a left,keepV b right⟩
  intro d hit
  exact ((joined d (num 0)).mp hit).elim
    (fun yes => (first d yes).mono keepU)
    (fun yes => (second d yes).mono keepV)

theorem conjunction (left : Form a) (right : Form b) : Form (andCode a b) := by
  obtain ⟨nodes,closed,left,right⟩ := combine left right
  exact record closed (.inr (.inr (.inl ⟨a,b,rfl,left,right⟩)))

theorem disjunction (left : Form a) (right : Form b) : Form (orCode a b) := by
  obtain ⟨nodes,closed,left,right⟩ := combine left right
  exact record closed (.inr (.inr (.inr ⟨a,b,rfl,left,right⟩)))

theorem view (member : Form c) :
    QuantifierFree.Form c ∨
      (∃ i a, c = atom 4 i a ∧ Form a) ∨
      (∃ a b, c = andCode a b ∧ Form a ∧ Form b) ∨
      ∃ a b, c = orCode a b ∧ Form a ∧ Form b := by
  obtain ⟨nodes,hit,closed⟩ := member
  rcases closed c hit with qf | ⟨i,a,shape,child⟩ |
    ⟨a,b,shape,left,right⟩ | ⟨a,b,shape,left,right⟩
  · exact .inl qf
  · exact .inr (.inl ⟨i,a,shape,nodes,child,closed⟩)
  · exact .inr (.inr (.inl
      ⟨a,b,shape,⟨nodes,left,closed⟩,⟨nodes,right,closed⟩⟩))
  · exact .inr (.inr (.inr
      ⟨a,b,shape,⟨nodes,left,closed⟩,⟨nodes,right,closed⟩⟩))

theorem formed (member : Form c) : WF c := by
  let P := fun d : M => Form d → WF d
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (app₁ NormImages.wfDefined (dt_var 0))
  suffices P c from this member
  apply strong_induction_on c dp
  intro d ih member
  rcases view member with qf | ⟨i,a,rfl,child⟩ |
    ⟨a,b,rfl,left,right⟩ | ⟨a,b,rfl,left,right⟩
  · exact QuantifierFree.formed qf
  · exact RawTree.wfAllIntro i (ih a (Choice.rightSmall 4 i a) child)
  · exact RawTree.wfNegIntro (RawTree.wfImpIntro
      (ih a (andSmall a b).1 left)
      (RawTree.wfNegIntro (ih b (andSmall a b).2 right)))
  · exact RawTree.wfImpIntro
      (RawTree.wfNegIntro (ih a (orSmall a b).1 left))
      (ih b (orSmall a b).2 right)

theorem andMembers {bound : M} (member : RankSlice.Family bound (andCode a b)) :
    RankSlice.Family bound a ∧ RankSlice.Family bound b :=
  ⟨member.negative.implication.1,member.negative.implication.2.negative⟩

theorem orMembers {bound : M} (member : RankSlice.Family bound (orCode a b)) :
    RankSlice.Family bound a ∧ RankSlice.Family bound b :=
  ⟨member.implication.1.negative,member.implication.2⟩

theorem andRead (compatible : Free.Compatible p s cut e row)
    (small : lt (andCode a b) cut) :
    bit row (andCode a b) ↔ (bit row a ∧ bit row b) := by
  have middleSmall := lt_trans (Choice.negSmall (atom 3 a (negCode b))) small
  have rightSmall := lt_trans (Choice.rightSmall 3 a (negCode b)) middleSmall
  have exterior : bit row (andCode a b) ↔ ¬ bit row (atom 3 a (negCode b)) :=
    compatible.neg small
  have middle := compatible.imp middleSmall
  have last := compatible.neg rightSmall
  constructor
  · intro yes
    have noImp := exterior.mp yes
    constructor
    · apply Classical.byContradiction
      intro noA
      exact noImp (middle.mpr (fun ha => (noA ha).elim))
    · apply Classical.byContradiction
      intro noB
      exact noImp (middle.mpr (fun _ => last.mpr noB))
  · intro both
    exact exterior.mpr (fun yes => last.mp (middle.mp yes both.1) both.2)

theorem orRead (compatible : Free.Compatible p s cut e row)
    (small : lt (orCode a b) cut) :
    bit row (orCode a b) ↔ (bit row a ∨ bit row b) := by
  have leftSmall := lt_trans (Choice.leftSmall 3 (negCode a) b) small
  have whole : bit row (orCode a b) ↔ (bit row (negCode a) → bit row b) :=
    compatible.imp small
  have negative := compatible.neg leftSmall
  constructor
  · intro yes
    by_cases left : bit row a
    · exact .inl left
    · exact .inr (whole.mp yes (negative.mpr left))
  · intro either
    apply whole.mpr
    intro noA
    exact either.elim (fun yes => (negative.mp noA yes).elim) id

theorem tableAnd
    (joint : GlobalFiniteTable h p s cut table)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair (andCode a b) e) cut) :
    mark table (andCode a b) e ↔ (mark table a e ∧ mark table b e) := by
  obtain ⟨row,checked,matching⟩ := joint.1 (andCode a b) e typed small
  have top := lt_succ_self (andCode a b)
  exact (matching _ top).symm.trans
    ((andRead checked.1 top).trans
      (and_congr
        (matching a (lt_trans (andSmall a b).1 top))
        (matching b (lt_trans (andSmall a b).2 top))))

theorem tableOr
    (joint : GlobalFiniteTable h p s cut table)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair (orCode a b) e) cut) :
    mark table (orCode a b) e ↔ (mark table a e ∨ mark table b e) := by
  obtain ⟨row,checked,matching⟩ := joint.1 (orCode a b) e typed small
  have top := lt_succ_self (orCode a b)
  exact (matching _ top).symm.trans
    ((orRead checked.1 top).trans
      (or_congr
        (matching a (lt_trans (orSmall a b).1 top))
        (matching b (lt_trans (orSmall a b).2 top))))

theorem forceAnd (left : LocalForces p s a e True)
    (right : LocalForces p s b e True) :
    LocalForces p s (andCode a b) e True := by
  intro row checked
  have top := lt_succ_self (andCode a b)
  have yesA := (left row (checked.restrict
    (succ_le_of_lt (lt_trans (andSmall a b).1 top)))).mpr trivial
  have yesB := (right row (checked.restrict
    (succ_le_of_lt (lt_trans (andSmall a b).2 top)))).mpr trivial
  exact iff_of_true ((andRead checked.1 top).mpr ⟨yesA,yesB⟩) trivial

theorem forceOrLeft (left : LocalForces p s a e True) :
    LocalForces p s (orCode a b) e True := by
  intro row checked
  have top := lt_succ_self (orCode a b)
  have yes := (left row (checked.restrict
    (succ_le_of_lt (lt_trans (orSmall a b).1 top)))).mpr trivial
  exact iff_of_true ((orRead checked.1 top).mpr (.inl yes)) trivial

theorem forceOrRight (right : LocalForces p s b e True) :
    LocalForces p s (orCode a b) e True := by
  intro row checked
  have top := lt_succ_self (orCode a b)
  have yes := (right row (checked.restrict
    (succ_le_of_lt (lt_trans (orSmall a b).2 top)))).mpr trivial
  exact iff_of_true ((orRead checked.1 top).mpr (.inr yes)) trivial

theorem eventualAnd
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (typed : Assignment.Admissible (names h) e)
    (source : RelativeResponses.EventuallyTrue F k old (andCode a b) e) :
    RelativeResponses.EventuallyTrue F k old a e ∧
      RelativeResponses.EventuallyTrue F k old b e := by
  obtain ⟨bound,ready⟩ := source
  let point := pair (andCode a b) e
  let limit := add bound (S point)
  have later (cut table : M) (large : le limit cut) (good : F cut table)
      (history : ExtendibleTables.Prefix k old table) :
      mark table a e ∧ mark table b e := by
    have above := le_trans (le_add_right bound (S point)) large
    have small : lt point cut :=
      lt_of_lt_of_le (lt_succ_self point)
        (le_trans (le_add_left bound (S point)) large)
    obtain ⟨p,s,u,v,_,_,_,_,joint⟩ := (actual cut table good).1
    exact (tableAnd joint typed small).mp (ready cut table above good history)
  exact ⟨⟨limit,fun cut table large good history =>
    (later cut table large good history).1⟩,
    ⟨limit,fun cut table large good history =>
      (later cut table large good history).2⟩⟩

/-- A true disjunction is split only in a real stable continuation.
The same F and every old prefix bit are retained. -/
theorem chooseDisj
    (familyDefined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (typed : Assignment.Admissible (names h) e)
    (source : RelativeResponses.EventuallyTrue F k old (orCode a b) e) :
    ∃ later table, le k later ∧ F later table ∧
      ExtendibleTables.Prefix k old table ∧ ExtendibleTables.Extendible F later table ∧
      (RelativeResponses.EventuallyTrue F later table a e ∨
        RelativeResponses.EventuallyTrue F later table b e) := by
  obtain ⟨bound,ready⟩ := source
  let point := pair (orCode a b) e
  let later := add k (add bound (S point))
  have above : le k later := le_add_right k (add bound (S point))
  have rest : le (add bound (S point)) later := le_add_left k (add bound (S point))
  have large : le bound later := le_trans (le_add_right bound (S point)) rest
  have small : lt point later :=
    lt_of_lt_of_le (lt_succ_self point) (le_trans (le_add_left bound (S point)) rest)
  obtain ⟨table,good,history,continued⟩ :=
    stable.extend familyDefined closed later
  obtain ⟨p,s,u,v,_,_,_,_,joint⟩ := (actual later table good).1
  have either := (tableOr joint typed small).mp
    (ready later table large good history)
  refine ⟨later,table,above,good,history,continued,?_⟩
  rcases either with left | right
  · exact .inl (RelativeResponses.EventuallyTrue.ofPrefix
      (MultiArchiveMax.pointSmall (.inl (orSmall a b).1) small) left)
  · exact .inr (RelativeResponses.EventuallyTrue.ofPrefix
      (MultiArchiveMax.pointSmall (.inl (orSmall a b).2) small) right)

#print axioms formed
#print axioms andRead
#print axioms orRead
#print axioms forceAnd
#print axioms chooseDisj
end LTF.RULES.RankTail.PositiveForm
