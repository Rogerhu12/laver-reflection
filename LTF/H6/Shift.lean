import LTF.H6.Batch
import LTF.H6.Maps
import LTF.H6.FiniteGraph

/-! T12 in the same typed universe and on the same tuple as T01–T09.
We construct a set of pairs even for the infinite source. -/
namespace LTF.H6.Shift
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.D.Internal.Supply (hide)
open Names (mem domain boundary graph target)
open B.ArithGraph (Entry)
variable {M : Type} [Ops M] [IsPA M] {j h : M}

theorem maps {V W f : Obj h}
    (src : V.val = boundary j) (dst : W.val = boundary (S j))
    (fn : f.val = graph j) : FiniteGraph.Maps rel f V W := by
  have source (x : Obj h) : rel x V ↔ domain x.val j := by
    rw [rel,src,Names.mem_bound]
  have image (x : Obj h) : rel x W ↔ domain x.val (S j) := by
    rw [rel,dst,Names.mem_bound]
  have eq (x y : Obj h) : Entry rel f x y ↔ domain x.val j ∧ target x.val y.val := by
    rw [FiniteGraph.read,fn,Names.graph_eq]
  have small (x : M) (d : domain x (S j)) : domain x h :=
    Names.initial W.property (by rw [dst,Names.mem_bound]; exact d)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p a
    rw [rel,fn,Names.mem_graph] at a
    obtain ⟨_,x,y,dx,t,o⟩ := a
    let u : Obj h := ⟨x,small x (Names.inc dx)⟩
    let v : Obj h := ⟨y,small y (Names.target_domain dx t)⟩
    exact ⟨u,v,(source u).mpr dx,FiniteGraph.pairOf (Names.decodeOP o)⟩
  · intro x dx
    have d := (source x).mp dx
    obtain ⟨y,t⟩ := Names.target_total x.val
    let v : Obj h := ⟨y,small y (Names.target_domain d t)⟩
    exact ⟨v,(eq x v).mpr ⟨d,t⟩,fun z e =>
      Subtype.ext (Names.target_unique t ((eq x z).mp e).2)⟩
  · intro x y e
    obtain ⟨d,t⟩ := (eq x y).mp e
    exact (image y).mpr (Names.target_domain d t)

def graphName : Form 14 :=
  .eq (.var 0) (Names.Code.graphT (Laver.Arith.next (.var 6)))
def tuple : Form 14 := .and Batch.seed graphName

theorem choose : Proof [] (hide 8 6 tuple) := by
  apply I.consequence
  intro N _ _ ρ _
  let m := ρ 0
  let j := add m (num 2)
  have e : j = S (S m) := by
    rw [show j = add m (num 2) from rfl,numeral 1,add_succ]
    rfl
  have d : domain (graph (S m)) (S j) := Names.graph_dom (by rw [e]; exact lt_succ_self _)
  simp only [hide,sat_ex]
  refine ⟨Names.ord (num 0) m,Names.ord (S j) (num 0),Names.ord (S (S j)) (num 0),
    boundary (S m),boundary j,graph (S m),?_⟩
  rw [tuple,sat_and]
  exact ⟨(Batch.seedAt _).mpr ⟨rfl,rfl,rfl,rfl,rfl,d⟩,rfl⟩

theorem atTuple (σ : Fin 14 → M) (d : Batch.Witness σ) (f : σ 0 = graph (S (σ 6))) :
    sat σ (Top.functionGraph a) := by
  apply (Semantics.part stage (B.EmbeddingFormula.mapsTo 5 3 4 (m := 6)) σ
    (Batch.assignment d) rfl (fun _ => rfl)).mpr
  rw [FiniteGraph.holds_maps]
  exact maps (j := S (σ 6)) d.src (d.tgt.trans (congrArg boundary (Batch.norm σ))) f

theorem functionGraph {Γ : Context 14} (s : Proof Γ Batch.seed)
    (f : Proof Γ graphName) : Proof Γ (Top.functionGraph a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  exact atTuple ρ ((Batch.seedAt ρ).mp (soundCtx s ρ ctx)) (soundCtx f ρ ctx)

theorem simultaneous :
    Proof [] (hide 8 6 (.and Batch.fields (Top.functionGraph a))) := by
  apply Top.mapHidden 6 choose
  apply I.consequence
  intro N _ _ ρ ctx
  have u := (sat_and ..).mp (ctx tuple (.head _))
  rw [sat_and]
  refine ⟨soundCtx Batch.project ρ ?_, atTuple ρ ((Batch.seedAt _).mp u.1) u.2⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact u.1

#print axioms maps
#print axioms functionGraph
#print axioms simultaneous
end LTF.H6.Shift
