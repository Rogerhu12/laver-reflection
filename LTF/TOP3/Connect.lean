import LTF.TOP3.Construct
import LTF.TOP3.Unit

/-! T3-R. Choose names after fixing the boundary and the restricted map.
The trace and the table comparison use this map and the same two levels.
All indices of the trace, including the last one, lie in the PA model. -/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B.ArithGraph (InOmega)
open LTF.D.Internal.Supply (hide)

namespace Reading

variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {V W e l t : α} (R : Reading a ρ r)

/-- A cut in the raw domain may have several representatives of one object.
The copy equation is only tested on upper names. -/
theorem boundaryAtCut {cut : M → Prop} (rep : sat ρ a.represented)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    (row : ∀ Y, r Y W ↔ ∃ x, cut x ∧ R.link x Y)
    (copy : ∀ x, sat (ext x ρ) a.upper → (cut x ↔ ∃ d, sat (ext d (ext x ρ)) a.copy)) :
    R.Boundary W := by
  apply R.boundaryOfCopied rep (fun _ _ h => extn h)
  intro Y
  rw [row]
  constructor
  · rintro ⟨x,hx,n⟩
    obtain ⟨d,ok⟩ := (copy x ((R.typed x).mpr ⟨Y,n⟩)).mp hx
    exact ⟨x,d,n,ok⟩
  · rintro ⟨x,d,n,ok⟩
    exact ⟨x,(copy x ((R.typed x).mpr ⟨Y,n⟩)).mpr ⟨d,ok⟩,n⟩

open LTF.L1.Rows (atUn atRel pop un rel)

/-- A representative of the exact trimmed row gives T03 directly. No
second choice of a target and no quotient-invariance test are needed. -/
theorem boundaryOfRow {cut : M → Prop}
    (row : ∃ d, R.link d W ∧ ∀ x, Rows.edge a ρ x d ↔ cut x ∧ sat (ext x ρ) a.upper)
    (copy : ∀ x, sat (ext x ρ) a.upper → (cut x ↔ ∃ b, sat (ext b (ext x ρ)) a.copy)) :
    R.Boundary W := by
  obtain ⟨d,link,rule⟩ := row
  refine ⟨d,link,?_⟩
  change sat (ext d ρ) (.all (.iff (rel 2 a.edge 0 1)
    (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0))))
  simp only [sat,sat_iff,sat_and,sat_ex,atRel 2,atRel 3,atUn 2,pop 2,pop 1,pop 0]
  intro x
  refine (rule x).trans ?_
  exact ⟨fun ⟨k,h⟩ => ⟨(copy x h).mp k,h⟩,fun ⟨k,h⟩ => ⟨(copy x h).mpr k,h⟩⟩

/-- The representation formula itself follows at the same representative
if the copy relation preserves the lower and upper domain tests. -/
theorem representedOfBoundary (raw : R.Boundary W) (inc : sat ρ a.preserves) :
    sat ρ a.represented := by
  change sat ρ (.all (.all (.imp (rel 2 a.copy 1 0)
    (.iff (un 2 a.lower 1) (un 2 a.upper 0))))) at inc
  simp only [sat,sat_iff,atRel 2,atUn 2,pop 1,pop 0] at inc
  have row := R.boundaryAt raw
  obtain ⟨w,ww,hw⟩ := raw
  change sat ρ (.ex (.and (un 1 a.upper 0) (.and a.raw
    (.all (.all (.imp (un 3 a.upper 1) (.imp (rel 3 a.sim 2 1)
      (.imp (un 3 a.upper 0) (.iff (Top.member a 3 0 1)
        (.ex (.ex (.and (rel 5 a.copy 0 1) (.and (un 5 a.lower 0) (rel 5 a.sim 1 2))))))))))))))
  rw [sat_ex]
  refine ⟨w,(sat_and ..).mpr ⟨(atUn 1 (ext w ρ) a.upper 0).mpr ((R.typed w).mpr ⟨W,ww⟩),
    (sat_and ..).mpr ⟨hw,?_⟩⟩⟩
  simp only [sat,sat_iff,sat_ex,sat_and,atRel 3,atUn 3,atRel 5,atUn 5,
    pop 4,pop 3,pop 2,pop 1,pop 0]
  intro u v hu eq hv
  obtain ⟨U,nu⟩ := (R.typed u).mp hu
  obtain ⟨V,nv⟩ := (R.typed v).mp hv
  have e : W = U := (R.same ww nu).mp eq
  have n : R.link u W := e.symm ▸ nu
  let σ := ext v (ext u (ext w ρ))
  refine (R.member (j := 3) σ 0 1 rfl nv n).trans ((row V).trans ?_)
  constructor
  · rintro ⟨y,x,hy,cp⟩
    exact ⟨y,x,cp,(inc x y cp).mpr ((R.typed y).mpr ⟨V,hy⟩),(R.same hy nv).mpr rfl⟩
  · rintro ⟨y,x,cp,hx,sim⟩
    obtain ⟨Y,ny⟩ := (R.typed y).mp ((inc x y cp).mp hx)
    have ey := (R.same ny nv).mp sim
    exact ⟨y,x,ey ▸ ny,cp⟩

variable [IsPA M]

/-- The external data do not contain a numeral representative, a run
graph, or any language or satisfaction sets. The same widths used to find
the critical values are packed back into the body. -/
theorem fromTrace (raw : R.Boundary W)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (order : r l t)
    (source : H6.Rank.Stage r l V) (target : H6.Rank.Stage r t W)
    (maps : H6.FiniteGraph.Maps r e V W)
    (move : Staged.Data r V W e) (T : R.Trace (ρ 0) V W e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  obtain ⟨z,hz⟩ := TOP2.separate (move.separation (.neg (.eq 0 0))) (fun _ => W) W
  have empty : ∀ x, ¬ r x z := fun x hx => ((hz x).mp hx).2 rfl
  obtain ⟨h,K,hist⟩ := R.adjoinHistory (ρ 0) ⟨z,empty⟩ T.put
  let θ := snoc 5 (snoc 4 (snoc 3 (snoc 2 (snoc 1 (fun _ => K) l) t) V) W) e
  have family : Staged.Histories r θ := ⟨⟨left,right,source,target⟩,order,maps⟩
  have widths := family.widths move
  have act : R.Action K l e :=
    Trace.action T (θ := θ) hist family.toHistories maps widths
  exact R.hide_iff.mpr ⟨h,K,l,t,V,W,e,hist,raw,
    ⟨R.inOmega hist,left,right,above,order,source,target,maps,widths,R.ofAction hist act⟩⟩

/-- Obtain a definable trace from the internal row step. -/
theorem fromSteps (raw : R.Boundary W)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (order : r l t)
    (source : H6.Rank.Stage r l V) (target : H6.Rank.Stage r t W)
    (maps : H6.FiniteGraph.Maps r e V W)
    (move : Staged.Data r V W e) (put : Critical.Adjoin r)
    (steps : Unit.Steps R (ρ 0) e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  obtain ⟨T⟩ := steps.traceOf (V := V) (W := W) move.support move.extensional put move.minimal
  exact R.fromTrace raw left right above order source target maps move T

/-- Adjunction for arbitrary objects follows by putting both in a single
transitive stage and applying one separation instance there. -/
theorem adjoinOfRanks {ω : α} {rank stage succ : α → α}
    (laws : G.RankLaws r ω rank stage succ)
    (sep : B.Valid r (B.ZAx.sep (.imp (.neg (.mem 0 1)) (.eq 0 2))).form) :
    Critical.Adjoin r := by
  intro x y
  have common : ∃ i, G.Ordinal r i ∧ r (rank x) i ∧ r (rank y) i := by
    have up (u v : α) (e : r (rank u) (rank v)) : r (rank u) (succ (rank v)) :=
      (laws.ordSucc _ (laws.ordRank v)).1 _ (laws.step _) _ e
    rcases laws.cmp _ _ (laws.ordRank x) (laws.ordRank y) with e | e | e
    · exact ⟨_,laws.ordSucc _ (laws.ordRank x),laws.step _,by rw [← e]; exact laws.step _⟩
    · exact ⟨_,laws.ordSucc _ (laws.ordRank y),up _ _ e,laws.step _⟩
    · exact ⟨_,laws.ordSucc _ (laws.ordRank x),laws.step _,up _ _ e⟩
  obtain ⟨i,ord,hx,hy⟩ := common
  have xi := (laws.mem _ ord x).mpr hx
  have yi := (laws.mem _ ord y).mpr hy
  obtain ⟨_,_,_,_,_,last,rule⟩ := laws.rankStage i ord
  obtain ⟨j,B,ji,hB,xB⟩ := (rule _ _ last x).mp xi
  let θ : Nat → α := fun k => if k = 1 then x else y
  obtain ⟨z,hz⟩ := TOP2.separate sep θ (stage i)
  have law (a : α) : r a z ↔ r a (stage i) ∧ (¬ r a x → a = y) := hz a
  refine ⟨z,fun a => (law a).trans ?_⟩
  constructor
  · rintro ⟨_,h⟩
    by_cases p : r a x
    · exact .inl p
    · exact .inr (h p)
  · rintro (ax|rfl)
    · obtain ⟨k,C,kj,hC,aC⟩ := (rule _ _ hB a).mp (xB _ ax)
      exact ⟨(rule _ _ last a).mpr ⟨k,C,ord.1 _ ji _ kj,hC,aC⟩,fun no => (no ax).elim⟩
    · exact ⟨yi,fun _ => rfl⟩

/-- A single PA formula for the lower rows and a one-step rule suffice
through the internal length. No externally indexed orbit is supplied. -/
theorem fromRows {ω : α} {rank stage succ : α → α}
    (raw : R.Boundary W)
    (laws : G.RankLaws r ω rank stage succ) (om : ∀ i, r i ω ↔ InOmega r i)
    (src : G.Segment r ω rank stage succ V) (dst : G.Segment r ω rank stage succ W)
    (edge : r V W) (maps : H6.FiniteGraph.Maps r e V W)
    (move : Staged.Data r V W e)
    (steps : Unit.Steps R (ρ 0) e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  obtain ⟨_,left,above,s⟩ := src.identify laws
  obtain ⟨_,right,_,t⟩ := dst.identify laws
  have put := adjoinOfRanks laws (move.separation _)
  exact R.fromSteps raw left right ⟨ω,above,om⟩ (dst.rise laws edge)
    (stageOfRank s) (stageOfRank t) maps move put steps

/-- Simultaneous input from two consecutive cuts. The variable c names
the source object in the target cut. The consequent requests exactly the
six witnesses of the original template in the original context. -/
theorem fromCut {cut : M → Prop} {ω : α} {rank stage succ : α → α}
    (rep : sat ρ a.represented)
    (row : ∀ Y, r Y W ↔ ∃ x, cut x ∧ R.link x Y)
    (copy : ∀ x, sat (ext x ρ) a.upper → (cut x ↔ ∃ d, sat (ext d (ext x ρ)) a.copy))
    (name : ∃ c, cut c ∧ R.link c V)
    (laws : G.RankLaws r ω rank stage succ) (om : ∀ i, r i ω ↔ InOmega r i)
    (src : G.Segment r ω rank stage succ V) (dst : G.Segment r ω rank stage succ W)
    (maps : H6.FiniteGraph.Maps r e V W)
    (move : Staged.Data r V W e) (steps : Unit.Steps R (ρ 0) e) :
    sat ρ (hide 8 6 (Top.body a)) :=
  R.fromRows (R.boundaryAtCut rep move.extensional row copy) laws om src dst
    ((row V).mpr name) maps move steps

end Reading

variable {a : I.Levels} {Γ : Context 8}

/-- The arithmetic argument is the first slot of ρ. No conversion of
that element to a Lean natural number occurs. -/
theorem constructAtCuts
    (cuts : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 8 → M), SatCtx ρ Γ →
      ∃ (α : Type) (r : α → α → Prop) (R : Reading a ρ r)
        (cut : M → Prop) (V W e ω : α) (rank stage succ : α → α),
        (∀ Y, r Y W ↔ ∃ x, cut x ∧ R.link x Y) ∧
        (∀ x, sat (ext x ρ) a.upper → (cut x ↔ ∃ d, sat (ext d (ext x ρ)) a.copy)) ∧
        (∃ c, cut c ∧ R.link c V) ∧
        G.RankLaws r ω rank stage succ ∧ (∀ i, r i ω ↔ InOmega r i) ∧
        G.Segment r ω rank stage succ V ∧ G.Segment r ω rank stage succ W ∧
        H6.FiniteGraph.Maps r e V W ∧ Staged.Data r V W e ∧
        Nonempty (Unit.Steps R (ρ 0) e)) :
    Top.Construction a (a.represented :: Γ) := by
  apply construction_iff.mpr
  apply I.consequence
  intro M _ _ ρ ctx
  have base : SatCtx ρ Γ := fun _ h => ctx _ (.tail _ h)
  obtain ⟨α,r,R,cut,V,W,e,ω,rank,stage,succ,row,copy,name,laws,om,src,dst,maps,move,⟨steps⟩⟩ :=
    cuts M ρ base
  exact R.fromCut (ctx _ (.head _)) row copy name laws om src dst maps move steps

#print axioms Reading.boundaryOfRow
#print axioms Reading.representedOfBoundary
#print axioms Reading.fromTrace
#print axioms Reading.fromSteps
#print axioms Reading.adjoinOfRanks
#print axioms Reading.fromRows
#print axioms constructAtCuts
end LTF.TOP3
