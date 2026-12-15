import LTF.G.Ranks
import LTF.TOP3.Pack
import LTF.TOP3.Internal
import LTF.TOP3.BuildHistory
import LTF.TOP2.QuotientSeparation
import LTF.TOP2.Interpretation
import LTF.TOP3.Assembly

/-! T3-R. Reuse the original formula for each hidden tuple. A semantic
construction can choose its representatives as a function of the PA
environment, without adding parameters to the context. -/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.D.Internal.Supply (hide)

private theorem tablesOfTransfer {a : I.Levels} {Δ : Context 14}
    (h : Proof Δ (Top.transfer a)) : Top.TableProof a Δ := by
  let Θ := Top.width a :: raiseCtx Δ
  let Ξ := Top.tables a :: Top.raised Θ 3
  have choose : Proof Θ (hide 15 3 (Top.tables a)) := by
    unfold Top.transfer at h
    exact (h.fresh.more _).mp (.here _ _)
  have p : Proof Ξ (Top.tables a) := .here _ _
  unfold Top.tables at p
  exact ⟨Top.tables a,choose,p.fst,p.snd.fst,p.snd.snd.fst,p.snd.snd.snd.fst,
    p.snd.snd.snd.snd⟩

theorem construction_iff {a : I.Levels} {Γ : Context 8} :
    Top.Construction a Γ ↔ Proof Γ (hide 8 6 (Top.body a)) := by
  refine ⟨Top.realize a,fun h => ⟨Top.body a,h,?_⟩⟩
  let Δ := Top.body a :: Top.raised Γ 6
  have p : Proof Δ (Top.body a) := .here _ _
  unfold Top.body at p
  have l := p.snd.snd.snd
  have k := l.snd.snd.snd
  have s := k.snd.snd
  have t := s.snd.snd.snd
  exact ⟨p.fst,p.snd.fst,p.snd.snd.fst,l.fst,l.snd.fst,l.snd.snd.fst,k.fst,
    k.snd.fst,s.fst,s.snd.fst,s.snd.snd.fst,tablesOfTransfer t.fst,Critical.components t.snd⟩

theorem Staged.Histories.widths {α : Type} {r : α → α → Prop} {θ : Nat → α}
    (family : Staged.Histories r θ) (move : Staged.Data r (θ 3) (θ 4) (θ 5)) :
    Matrix.Widths r (θ 5) (θ 3) (θ 4) := by
  intro n hn
  obtain ⟨F,S,T,both⟩ := TOP2.Interface.construct family.toHistories move.support hn
  exact ⟨F,S,T,both.1,both.2.1,both.2.2,Staged.Data.agreement (θ := θ) move family hn both⟩

namespace Reading
open LTF.B.ArithGraph (InOmega)
variable {M : Type} [Ops M] [IsPA M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} (R : Reading a ρ r)

/-- The natural test and the critical graph are both obtained from the
same internal list. Each width chooses one language and the two full
tables on which the transfer proof is invoked. -/
theorem fromHistory {h : M} {K l t V W e : α}
    (hist : R.History h (ρ 0) K) (raw : R.Boundary W)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (order : r l t)
    (source : H6.Rank.Stage r l V) (target : H6.Rank.Stage r t W)
    (maps : H6.FiniteGraph.Maps r e V W) (action : R.Action K l e)
    (move : Staged.Data r V W e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  apply R.hide_iff.mpr
  refine ⟨h,K,l,t,V,W,e,hist,raw,R.inOmega hist,left,right,above,order,source,target,maps,
    ?_,R.ofAction hist action⟩
  let θ := snoc 5 (snoc 4 (snoc 3 (snoc 2 (snoc 1 (fun _ => K) l) t) V) W) e
  have family : Staged.Histories r θ :=
    ⟨⟨left,right,source,target⟩,order,maps⟩
  exact family.widths move

theorem stageOfRank {l V : α} (s : G.RankStage r l V) :
    H6.Rank.Stage r l V := by
  obtain ⟨D,H,succ,pairs,values,last,rule⟩ := s
  refine ⟨D,H,succ,⟨pairs,?_⟩,last,rule⟩
  intro i hi
  obtain ⟨x,hx,uniq⟩ := values i hi
  exact ⟨x,hx,fun y hy => (uniq y hy).symm⟩

/-- The rank assignments determine the two limits. The underlying
representation, the action and the rank laws are common inputs.
The three tables are constructed here for this one list. -/
theorem fromSegments {V W e ω K : α} {h : M} {rank stage succ : α → α}
    (rep : sat ρ a.represented)
    (laws : G.RankLaws r ω rank stage succ)
    (omega : ∀ x, r x ω ↔ InOmega r x)
    (src : G.Segment r ω rank stage succ V)
    (dst : G.Segment r ω rank stage succ W)
    (edge : r V W) (row : ∀ x, r x W ↔ R.Copied x)
    (maps : H6.FiniteGraph.Maps r e V W)
    (hist : R.History h (ρ 0) K) (act : R.Action K (rank V) e)
    (move : Staged.Data r V W e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  have boundary := R.boundaryOfCopied rep laws.ext row
  obtain ⟨_,left,above,s⟩ := src.identify laws
  obtain ⟨_,right,_,t⟩ := dst.identify laws
  have step := dst.rise laws edge
  have source := stageOfRank s
  have target := stageOfRank t
  exact R.fromHistory hist boundary left right ⟨ω,above,omega⟩ step source target maps
    act move

end Reading

variable {a : I.Levels} {Γ : Context 8}

/-- A family of raw instances, closed on the raw edge relation. None
of the matrices asks for comparison of the two truth sets. -/
def RawCuts {M : Type} [Ops M] (a : I.Levels) (ρ : Fin 8 → M) :=
  B.Valid (Rows.edge a ρ)
    (B.ZAx.sep (TOP2.Quotient.Code.good (m := 1) 0).body).form ∧
  ∀ p q, q = (TOP2.Quotient.matrix p).body →
    B.Valid (Rows.edge a ρ) (B.ZAx.sep q).form

section Semantic
variable {M α : Type} [Ops M] {ρ : Fin 8 → M} {r : α → α → Prop}

/-- Work with the W determined by the raw copy equation and with
the endpoint K of a list of the specified PA length. No truth table,
iteration graph, or chain of externally chosen numerals is an input. -/
def Reading.Choices [IsPA M] (R : Reading a ρ r) :=
  ∀ W, (∀ x, r x W ↔ R.Copied x) →
    ∀ h K, R.History h (ρ 0) K →
    ∃ (V e ω : α) (rank stage succ : α → α),
      G.RankLaws r ω rank stage succ ∧
      (∀ x, r x ω ↔ B.ArithGraph.InOmega r x) ∧
      G.Segment r ω rank stage succ V ∧
      G.Segment r ω rank stage succ W ∧ r V W ∧
      H6.FiniteGraph.Maps r e V W ∧ R.Action K (rank V) e ∧
      Staged.Action r V W e

theorem Reading.ofChoices [IsPA M] (R : Reading a ρ r)
    (rep : sat ρ a.represented) (get : R.Choices)
    (rows : G.Rows r) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form)
    (reg : ∀ X, (∃ Z, r Z X) → ∃ Y, r Y X ∧ ∀ Z, r Z Y → ¬ r Z X) :
    sat ρ (hide 8 6 (Top.body a)) := by
  obtain ⟨W,hW⟩ := R.represented rep
  have row := R.boundaryAt hW
  obtain ⟨z,hz⟩ := TOP2.separate (sep (.neg (.eq 0 0))) (fun _ => W) W
  have empty : ∀ u, ¬ r u z := fun u hu => ((hz u).mp hu).2 rfl
  obtain ⟨h,K,hist⟩ := R.adjoinHistory (ρ 0) ⟨z,empty⟩ (Critical.adjoin rows)
  obtain ⟨V,e,ω,rank,stage,succ,laws,om,src,dst,edge,maps,act,shift⟩ := get W row h K hist
  have move : Staged.Data r V W e :=
    ⟨fun {x y} h => laws.ext x y h,sep,reg,rows.op,shift⟩
  exact R.fromSegments rep laws om src dst edge row maps hist act move

private theorem useQuotient [IsPA M] (D : TOP2.Interpretation.Realization a ρ)
    (rep : sat ρ a.represented) (cuts : RawCuts a ρ) (get : D.reading.Choices) :
    sat ρ (hide 8 6 (Top.body a)) := by
  apply D.reading.ofChoices rep get (TOP2.Quotient.rowsOfSeparation D.level cuts.1)
  · intro p
    obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (TOP2.Quotient.matrix p).body from ⟨_,rfl⟩)
    exact TOP2.Quotient.quotientSeparationAt D.level p q hq (cuts.2 p q hq)
  · intro X ne
    let p := B.Fm.mem 0 1
    obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (TOP2.Quotient.matrix p).body from ⟨_,rfl⟩)
    have slice := TOP2.Quotient.pullOfSeparationAt D.level p q hq (cuts.2 p q hq)
      (fun _ => X)
    exact D.level.foundation X slice ne

end Semantic

def SegmentInput (a : I.Levels) (Γ : Context 8) :=
  ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M), SatCtx ρ Γ →
    ∃ D : TOP2.Interpretation.Realization a ρ, RawCuts a ρ ∧ D.reading.Choices

/-- T28 in the original eight variables, with the representation
hypothesis retained in its original position. -/
theorem realizeSegments (input : SegmentInput a (a.represented :: Γ)) :
    Proof (a.represented :: Γ) (hide 8 6 (Top.body a)) := by
  apply I.consequence
  intro M _ _ ρ ctx
  obtain ⟨D,cuts,get⟩ := input M ρ ctx
  exact useQuotient D (ctx _ (.head _)) cuts get

theorem segmentConstruction (input : SegmentInput a (a.represented :: Γ)) :
    Top.Construction a (a.represented :: Γ) :=
  construction_iff.mpr (realizeSegments input)

#print axioms realizeSegments
#print axioms segmentConstruction
#print axioms Reading.fromSegments
#print axioms construction_iff
#print axioms Reading.fromHistory
end LTF.TOP3
