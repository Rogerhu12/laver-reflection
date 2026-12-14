import LTF.TOP2.BranchGrowLimit
import LTF.TOP2.LanguageMergeStream

/-!
# Three new limits and the upper history

The new limits come from successive internal iterations on the same
quotient. No well-foundedness premise on the three old block names
is used. Four additional separation instances and two collection
instances, together with the subset bound, supply the upper history.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B (Fm ZAx)
open LTF.TOP2.Branch.Grow (Regular)
open InductiveRank (Bound LocalExt)
variable {α : Type} {r : α → α → Prop} {ss : List Fm}

def growth : List Fm :=
  [Grow.keep.body,Grow.failure.body,Grow.succeed.body,Grow.reached.body]

def growthQueries : List Fm := [Grow.gather,Grow.run]

private theorem splitCuts (xs ys : List Fm) (h : PaidCuts r (xs ++ ys)) :
    PaidCuts r xs ∧ PaidCuts r ys :=
  ⟨fun p hp => h p (List.mem_append_left ys hp),
    fun p hp => h p (List.mem_append.mpr (.inr hp))⟩

private theorem stageCuts (pay : PaidCuts r (targets ss)) :
    PaidCuts r InductiveRank.matrices ∧ PaidCuts r InductiveRank.extra :=
  splitCuts (r := r) InductiveRank.matrices InductiveRank.extra
    (splitCuts (r := r) stageList ss (paidStage (ss := ss) pay)).1

private theorem history (rows : G.Rows r) (five : RangeCut.Five r)
    {a l t P : α} (early : G.Limit r a) (left : G.Limit r l)
    (right : G.Limit r t) (al : r a l) (lt : r l t) (big : Bound r t P)
    (extn : LocalExt r t P) (irr : ¬ r t t)
    (pay : PaidCuts r InductiveRank.matrices ∧ PaidCuts r InductiveRank.extra) :
    FullInput.Upper r := by
  obtain ⟨W,col,stage⟩ := InductiveRank.withColumn (r := r) rows right.1.1 irr big extn pay.1
  have above := InductiveRank.above (r := r) rows five big extn pay.2
    left right lt ⟨a,al,.inl early⟩ col stage
  exact ⟨l,t,W,left,right,above,lt,stage⟩

theorem Base.upperAt (L : Base r) (pay : PaidCuts L.mem (targets ss))
    {a l t P : L.World} (early : G.Limit L.mem a) (left : G.Limit L.mem l)
    (right : G.Limit L.mem t) (al : L.mem a l) (lt : L.mem l t) (big : Bound L.mem t P) :
    FullInput.Upper L.mem :=
  history (r := L.mem) L.operations (cuts ss pay).1 early left right al lt big
    (fun _ _ _ _ h => L.extensional h) (fun e => L.noPair e e)
    (stageCuts (ss := ss) pay)

private theorem four (ok : Fm → Prop) (k f u v : Fm)
    (p : ∀ q ∈ [k,f,u,v], ok q) : ok k ∧ ok f ∧ ok u ∧ ok v :=
  ⟨p k (.head _),p f (.tail _ (.head _)),p u (.tail _ (.tail _ (.head _))),
    p v (.tail _ (.tail _ (.tail _ (.head _))))⟩

private theorem higher (rows : G.Rows r)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (asymm : ∀ {x y}, r x y → ¬ r y x)
    {U e x : α} (ind : Grow.Inductive r U) (empty : ∀ u, ¬ r u e)
    (pay : PaidCuts r (targets ss)) (p : PaidCuts r growth)
    (col : ∀ f ∈ growthQueries, Collects r f)
    (ok : Regular r x) : ∃ y, G.Limit r y ∧ G.W r y ∧ r x y := by
  have h := four (fun q => B.Valid r (ZAx.sep q).form)
    Grow.keep.body Grow.failure.body Grow.succeed.body Grow.reached.body p
  exact Grow.extend (r := r) rows extn asymm (cuts ss pay).1.difference
    (flattenCut (ss := ss) pay) (col Grow.run (.tail _ (.head _)))
    h.2.2.1 h.2.2.2 ind empty ok

private theorem atTop (rows : G.Rows r) (power : Grow.Power r)
    (irr : ∀ x, ¬ r x x) (p : PaidCuts r growth)
    (col : ∀ f ∈ growthQueries, Collects r f)
    {t : α} (ord : G.Ordinal r t) (wf : G.W r t) : ∃ P, Bound r t P := by
  have h := four (fun q => B.Valid r (ZAx.sep q).form)
    Grow.keep.body Grow.failure.body Grow.succeed.body Grow.reached.body p
  exact Grow.boundAt (r := r) rows power (col Grow.gather (.head _)) h.1 h.2.1 irr ord wf

theorem Base.upper (L : Base r) (e : L.World) (empty : ∀ x, ¬ L.mem x e)
    {U : L.World} (ind : Grow.Inductive L.mem U)
    (pay : PaidCuts L.mem (targets ss)) (p : PaidCuts L.mem growth)
    (col : ∀ f ∈ growthQueries, Collects L.mem f)
    (power : Grow.Power L.mem) : FullInput.Upper L.mem := by
  have step {x : L.World} (ok : Regular L.mem x) :
      ∃ y, G.Limit L.mem y ∧ G.W L.mem y ∧ L.mem x y :=
    higher (r := L.mem) (ss := ss) L.operations (fun {_ _} h => L.extensional h)
      (fun {_ _} h f => L.noPair h f) ind empty pay p col ok
  obtain ⟨a,early,wa,_⟩ := step (Grow.emptyRegular empty)
  obtain ⟨l,left,wl,al⟩ := step (x := a) ⟨early.1,wa⟩
  obtain ⟨t,right,wt,lt⟩ := step (x := l) ⟨left.1,wl⟩
  obtain ⟨P,big⟩ := atTop (r := L.mem) L.operations power (fun _ h => L.noPair h h)
    p col right.1 wt
  exact L.upperAt (ss := ss) pay early left right al lt big

#print axioms Base.upperAt
#print axioms Base.upper
end LTF.TOP2.Branch.Merge
