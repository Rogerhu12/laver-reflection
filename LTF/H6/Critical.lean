import LTF.H6.RunPA
import LTF.H6.Graph
import LTF.H6.Limits

/-!
# Actual movement and iteration of the selected sequence

Every point of the internally coded list, including its last point,
belongs to the source of the one graph. The fixing calculation uses
all members of the first point.
-/
namespace LTF.H6.Run
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord domain mem)
open LTF.L1
variable {M : Type} [Ops M] [IsPA M] {m i : M}

theorem source (hi : lt i (S m)) : domain (point i) (S m) :=
  Names.ord_dom (succ_lt_succ (succ_lt_succ hi))

theorem moves (hi : lt i m) :
    G.Reads mem (Names.graph (S m)) (point i) (point (S i)) :=
  Names.graph_eq.mpr ⟨source (lt_succ.mpr (.inl hi)),Names.shift i _⟩

theorem fixes (m : M) {b : M} (hb : mem b (point (num 0))) :
    G.Reads mem (Names.graph (S m)) b b :=
  Names.graph_eq.mpr ⟨Names.initial (source (zero_lt_succ m)) hb,Names.fixes hb⟩

theorem firstMoves (m : M) :
    ¬ G.Reads mem (Names.graph (S m)) (point (num 0)) (point (num 0)) := by
  intro wrong
  have eq := Names.target_unique (Names.graph_eq.mp wrong).2 (Names.shift (num 0) (num 0))
  have step := (Names.ord_inj eq).1
  have lt : lt (S (S (num 0 : M))) (S (S (S (num 0)))) := lt_succ_self _
  rw [← step] at lt
  exact lt_irrefl _ lt

section Ordinal
open LTF.B.ArithGraph
open LTF.B.Fm (Holds)
variable {h : M} {θ : Nat → Obj h} {n : Nat}

private theorem transitive (x : Fin n) :
    Holds rel θ (B.EmbeddingFormula.transitive x).body ↔ Limits.closed (θ x) := by
  change Holds rel θ (univ (arr (B.ArithGraph.mem (fresh n) (u x))
    (univ (arr (B.ArithGraph.mem (fresh (n+1)) (u (fresh n)))
      (B.ArithGraph.mem (fresh (n+1)) (u₂ x)))))).body ↔ _
  simp only [holds_univ,holds_arr,holds_mem,u₂,read_new,read_old,Limits.closed]

theorem ordinal (x : Fin n) :
    Holds rel θ (B.EmbeddingFormula.ordinal x).body ↔ Limits.ordinal (θ x) := by
  change Holds rel θ (conj (B.EmbeddingFormula.transitive x)
    (conj (univ (arr (B.ArithGraph.mem (fresh n) (u x))
      (B.EmbeddingFormula.transitive (fresh n))))
      (univ (univ (arr
        (conj (B.ArithGraph.mem (u (fresh n)) (u₂ x))
          (B.ArithGraph.mem (fresh (n+1)) (u₂ x)))
        (disj (atMost (u (fresh n)) (fresh (n+1)))
          (B.ArithGraph.mem (fresh (n+1)) (u (fresh n))))))))).body ↔ _
  simp only [holds_conj,transitive,holds_univ,holds_arr,holds_mem,holds_disj,
    holds_atMost,AtMost,u₂,read_new,read_old,Limits.ordinal]

end Ordinal

namespace Data
variable {σ : Fin 18 → M}

theorem first (d : Data σ) (e : σ 4 = Names.graph (S (σ 10))) :
    sat σ (Top.moved a) := by
  apply (d.part (B.EmbeddingFormula.firstMoved 5 1 9)).mpr
  apply (FiniteGraph.holds_firstMoved ..).mpr
  refine ⟨?_,?_,?_,?_⟩
  · change mem (σ 0) (σ 8)
    rw [d.start,d.limit,left,point,point,Names.comparable]
    exact .inl (succ_lt_succ (succ_lt_succ (zero_lt_succ _)))
  · apply (ordinal ..).mpr
    exact Limits.ordinalAt (d.obj 9) (i := S (S (num 0))) (k := num 0) d.start
  · intro entry
    have raw : G.Reads mem (σ 4) (σ 0) (σ 0) := FiniteGraph.read.mp entry
    rw [e,d.start] at raw
    exact firstMoves _ raw
  · intro b hb
    apply FiniteGraph.read.mpr
    change G.Reads mem (σ 4) b.val b.val
    rw [e]
    apply fixes
    change mem b.val (σ 0) at hb
    rwa [d.start] at hb

theorem follows (d : Data σ) (e : σ 4 = Names.graph (S (σ 10))) :
    sat σ (Top.iteration a) := by
  apply d.iteration
  rw [e]
  exact fun _ hi => moves hi

end Data

def graphName : Form 14 :=
  .eq (.var 0) (Names.Code.graphT (Laver.Arith.next (.var 6)))

private theorem restore {n : Nat} {N : Type} [Ops N] {Γ : Context n}
    {σ : Fin (n+1) → N} (c : SatCtx σ (raiseCtx Γ)) :
    SatCtx (fun i => σ i.succ) Γ := by
  intro p hp
  have k := c _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [Form.lift,sat_sub] at k
  exact k

theorem movedAndSteps {Γ : Context 14} (e : Proof Γ graphName) :
    Proof (selector :: Top.raised Γ 4) (.and (Top.moved a) (Top.iteration a)) := by
  apply I.consequence
  intro N _ _ σ c
  have d := read σ (c _ (.head _))
  have r : SatCtx σ (raiseCtx (raiseCtx (raiseCtx (raiseCtx Γ)))) :=
    fun p hp => c _ (.tail _ hp)
  have g : σ 4 = Names.graph (S (σ 10)) :=
    soundCtx e _ (restore (restore (restore (restore r))))
  exact (sat_and ..).mpr ⟨d.first g,d.follows g⟩

theorem critical {Γ : Context 14} (s : Proof Γ seed) (e : Proof Γ graphName) :
    Top.RunProof a Γ := by
  obtain ⟨t,su,g,z,init⟩ := components Γ
  have m := movedAndSteps e
  exact ⟨selector,choose s,t,su,g,z,init,m.fst,m.snd⟩

theorem criticalPA {Γ : Context 14} (s : Proof Γ seed) (e : Proof Γ graphName) :
    Proof Γ (LTF.D.Internal.Supply.hide 14 4 (Top.run a)) :=
  Top.criticalPart a (critical s e)

#print axioms firstMoves
#print axioms critical
#print axioms criticalPA
end LTF.H6.Run
