import LTF.H6.Rank
import LTF.H6.ReadBound
import LTF.H6.Limits
import LTF.H6.TransferTest

/-! Test rank graphs independently of the chosen critical sequence.
This is a limitation of the four name constructors at every height. -/
namespace LTF.H6.Rank
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord mem graph)
open LTF.H6.Omega (numeral)
open LTF.B.ArithGraph (Entry)
open LTF.L1
variable {M : Type} [Ops M] [IsPA M] {h : M}

theorem initialLimits {x : Obj h} (l : Limits.written x) :
    Limits.closed x ∧ ∀ y, rel y x → Limits.closed y := by
  apply Classical.byContradiction
  intro no
  exact l fun ord _ => ord fun c cl => cl fun sub _ => no ⟨c,sub⟩

theorem everyNat {x : Obj h} (d : Limits.closed x)
    (a : ∃ w, rel w x ∧ ∀ i, rel i w ↔ B.ArithGraph.InOmega rel i) (k : M) :
    rel (numeral h k) x := by
  obtain ⟨w,b,f⟩ := a
  exact d w b _ ((f _).mpr ((Omega.inOmega _).mpr ⟨k,rfl⟩))

theorem missing (x V : Obj h) (l : Limits.written x)
    (a : ∃ w, rel w x ∧ ∀ i, rel i w ↔ B.ArithGraph.InOmega rel i) :
    ¬ Stage rel x V := by
  obtain ⟨trans,allTrans⟩ := initialLimits l
  rintro ⟨D,H,succ,fn,entry,_⟩
  have nz : ¬ mem (ord (num 0) (num 0)) H.val := by
    intro z
    obtain ⟨_,_,_,_,_,_,_,p⟩ := fn.1 (numeral h (num 0)) z
    exact Omega.zero h _ ((p _).mpr (.inl rfl))
  have inf : ¬ FiniteGraph.FiniteName H.val := by
    intro fin
    let i := numeral h H.val
    obtain ⟨w,g,_⟩ := fn.2 i ((succ i).mpr (.inl (everyNat trans a _)))
    exact lt_asymm (FiniteGraph.read_lt fin g).1 (snd_lt_pair _ _)
  rcases Names.inspect H.property with ⟨i,k,e,_⟩|⟨j,e,_⟩|⟨s,e,_,_⟩|⟨j,e,b⟩
  · obtain ⟨w,hw,_⟩ := entry
    change mem w.val H.val at hw
    rw [e] at hw nz
    exact nz (Names.ordinalHasZero hw)
  · rw [e] at nz
    exact nz (Names.mem_bound.mpr (Names.finite_dom _ _))
  · exact inf (.inr ⟨s,e⟩)
  · obtain ⟨w,d,one,zero⟩ := Names.separates j
    have up := Names.mono d (.inl (lt_trans (lt_succ_self _) b))
    let u : Obj h := ⟨w,up⟩
    obtain ⟨v,t⟩ := Names.target_total w
    let y : Obj h := ⟨v,Names.mono (Names.target_domain d t) (.inl b)⟩
    have g : Entry rel H u y := by
      rw [FiniteGraph.read,e]
      exact Names.graph_eq.mpr ⟨d,t⟩
    obtain ⟨p,hp,op⟩ := g
    obtain ⟨c,z,hc,q⟩ := fn.1 p hp
    have eq : u = c := Subtype.ext (G.op_unique (FiniteGraph.rawPair op)
      (FiniteGraph.rawPair q)).1
    have closed : Limits.closed u := by
      rw [eq]
      exact ((succ c).mp hc).elim (allTrans c) (fun r => r.symm ▸ trans)
    have z1 : rel (numeral h (num 0)) (numeral h (num 1)) :=
      Names.comparable.mpr (.inr ⟨rfl,zero_lt_one⟩)
    exact zero (closed (numeral h (num 1)) one _ z1)

theorem leftFailure (σ : Fin 14 → M) (d : sat σ (Top.domain a))
    (l : sat σ (Top.leftLimit a)) (above : sat σ (Top.beyond a)) :
    ¬ sat σ (Top.sourceRank a) := by
  let θ := Atomic.objects (by decide : 0 < 6) (Atomic.labels σ d)
  have w : Limits.written (θ 1) :=
    (Semantics.part stage (B.EmbeddingFormula.limit 1 (m := 6)) σ θ rfl (fun _ => rfl)).mp l
  have ab := (Semantics.part stage (B.EmbeddingFormula.aboveOmega 1 (m := 6))
    σ θ rfl (fun _ => rfl)).mp above
  rw [aboveAt] at ab
  intro r
  have st := (Semantics.part stage (B.EmbeddingFormula.rankStage 1 3 (m := 6))
    σ θ rfl (fun _ => rfl)).mp r
  rw [stageAt] at st
  exact missing _ _ w ab st

theorem noSourcePA : Proof [] (.imp (Top.domain a)
    (.imp (Top.leftLimit a) (.imp (Top.beyond a) (.neg (Top.sourceRank a))))) := by
  apply I.consequence
  intro N _ _ ρ _ d l b
  exact leftFailure ρ d l b

#print axioms missing
#print axioms noSourcePA
end LTF.H6.Rank
