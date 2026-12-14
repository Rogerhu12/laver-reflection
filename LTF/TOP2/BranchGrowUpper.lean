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

theorem Base.upperAt (L : Base r) (pay : PaidCuts L.mem (targets ss))
    {a l t P : L.World} (early : G.Limit L.mem a) (left : G.Limit L.mem l)
    (right : G.Limit L.mem t) (al : L.mem a l) (lt : L.mem l t) (big : Bound L.mem t P) :
    FullInput.Upper L.mem := by
  have extn : LocalExt L.mem t P := fun _ _ _ _ h => L.extensional h
  have step : PaidCuts L.mem stageList :=
    fun q h => paidStage pay q (List.mem_append_left _ h)
  have one : PaidCuts L.mem InductiveRank.matrices :=
    fun q h => step q (List.mem_append_left _ h)
  have two : PaidCuts L.mem InductiveRank.extra :=
    fun q h => step q (List.mem_append.mpr (.inr h))
  have irr : ¬ L.mem t t := fun e => L.noPair e e
  obtain ⟨W,col,stage⟩ := InductiveRank.withColumn L.operations right.1.1 irr big extn one
  have above := InductiveRank.above L.operations (cuts ss pay).1 big extn two
    left right lt ⟨a,al,.inl early⟩ col stage
  exact ⟨l,t,W,left,right,above,lt,stage⟩

theorem Base.upper (L : Base r) (e : L.World) (empty : ∀ x, ¬ L.mem x e)
    {U : L.World} (ind : Grow.Inductive L.mem U)
    (pay : PaidCuts L.mem (targets ss)) (p : PaidCuts L.mem growth)
    (col : ∀ f ∈ growthQueries, Collects L.mem f)
    (power : Grow.Power L.mem) : FullInput.Upper L.mem := by
  have higher {x : L.World} (ok : Regular L.mem x) :
      ∃ y, G.Limit L.mem y ∧ G.W L.mem y ∧ L.mem x y :=
    Grow.extend L.operations (fun {_ _} h => L.extensional h) (fun {_ _} h f => L.noPair h f)
      (cuts ss pay).1.difference (flattenCut pay)
      (col _ (.tail _ (.head _))) (p _ (.tail _ (.tail _ (.head _))))
      (p _ (.tail _ (.tail _ (.tail _ (.head _))))) ind empty ok
  obtain ⟨a,early,wa,_⟩ := higher (Grow.emptyRegular empty)
  obtain ⟨l,left,wl,al⟩ := higher (x := a) ⟨early.1,wa⟩
  obtain ⟨t,right,wt,lt⟩ := higher (x := l) ⟨left.1,wl⟩
  obtain ⟨P,big⟩ := Grow.boundAt L.operations power (col _ (.head _)) (p _ (.head _))
    (p _ (.tail _ (.head _))) (fun _ h => L.noPair h h) right.1 wt
  exact L.upperAt pay early left right al lt big

#print axioms Base.upperAt
#print axioms Base.upper
end LTF.TOP2.Branch.Merge
