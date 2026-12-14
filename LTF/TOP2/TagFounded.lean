import LTF.TOP2.TagLevelRows
import LTF.TOP2.TagMarker
import LTF.E.PAOrbit

/-!
# Internal foundation on the guarded levels

A definable family containing a numeric label has a least such
index. Otherwise it meets a least level, where each predecessor
would be numeric or would belong to an earlier level. Both choices
use the original PA order. No external well-order on that order
is required.
-/
namespace LTF.TOP2.TagLevel
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (path data)
open LTF.E.Coded.PAQuery (least_hit)
open LTF.TOP2.Intersections (combine)

variable {M : Type} [Ops M] [IsPA M]

/-- No nonnumeric visit can read from a parent with zero cell. -/
theorem underNumber (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (x v : M) :
    GuardCut.edge f o ρ x (pair (num 0) v) ↔
      ∃ u, x = pair (num 0) u ∧ lt u v := by
  let z := pair (num 0) v
  constructor
  · intro hit
    have numHit : sat (ext x (ext z ρ)) numeric := by
      apply Classical.byContradiction
      intro no
      have raw := ((Guard.edgeAt f o ρ x z).mp hit).1
      have range := ((Extension.edgeAt f o ρ x z).mp raw no).1
      obtain ⟨m,mark,_⟩ := ((data f o).range_spec ρ x z).mp range
      obtain ⟨t,_,e⟩ := (positive_spec ρ m z).mp mark
      have h := pair_pos m t
      rw [← (pair_inj e).1] at h
      exact lt_irrefl _ h
    obtain ⟨u,w,e,eq,small⟩ := (numeric_spec ρ x z).mp numHit
    rw [← (pair_inj eq).2] at small
    exact ⟨u,e,small⟩
  · rintro ⟨u,e,small⟩ no
    exact (no ((numeric_spec ρ x z).mpr ⟨u,v,e,rfl,small⟩)).elim

variable (f P : Form 10) (ρ : Fin 8 → M)

theorem definableMinimum (tr : sat ρ trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) (first path))
    {D : M → Prop} (dD : Definable D) (x : Point f ρ) (dx : D x.val) :
    ∃ y : Point f ρ, D y.val ∧ ∀ z : Point f ρ, relation f P ρ z y → ¬ D z.val := by
  let T := Probes.test f reader P
  by_cases digits : ∃ u, D (pair (num 0) u)
  · obtain ⟨u,du⟩ := digits
    have d : Definable (fun i => D (pair (num 0) i)) :=
      app₁ dD (dt_pair (dt_const (num 0)) (dt_var 0))
    obtain ⟨v,dv,firstV⟩ := least_hit d (b := u) du
    refine ⟨⟨_,TagMarker.number f reader ρ p hp v⟩,dv,?_⟩
    intro z e dz
    obtain ⟨w,eq,ltw⟩ := (underNumber f (combine f reader T) ρ z.val v).mp e
    rw [eq] at dz
    exact firstV w ltw dz
  let R := GuardCut.edge f reader ρ
  let H := fun k => ∃ z, D z ∧ R z (named p k)
  have dR : Definable₂ R := LabelProfiles.binary (Guard.guarded f reader).edge ρ
  have dH : Definable H := by
    let c := pair p (TagFresh.tail (num 0 : M))
    exact dp_ex (R := fun e : Fin 1 → M => fun z => D z ∧ R z (named p (e 0)))
      (dp_and (app₁ dD (dt_var 0)) (app₂ dR (dt_var 0)
        (dt_pair (dt_const c) (dt_pair (dt_const (num 2)) (dt_var 1)))))
  have hit : H x.val := ⟨x.val,dx,(read f ρ p hp x.val x.val).mpr
    ⟨x.property,atSelf _ _⟩⟩
  obtain ⟨k,⟨y,dy,hy⟩,firstK⟩ := least_hit dH hit
  obtain ⟨oldY,levelY⟩ := (read f ρ p hp k y).mp hy
  refine ⟨⟨y,oldY⟩,dy,?_⟩
  intro z e dz
  rcases descend f T ρ tr (x := z.val) oldY levelY e with ⟨v,eq⟩ | ⟨j,hj,levelZ⟩
  · rw [eq] at dz
    exact digits ⟨v,dz⟩
  · exact firstK j hj ⟨z.val,dz,(read f ρ p hp j z.val).mpr ⟨z.property,levelZ⟩⟩

/-- The family of predecessors of a given name is definable using
that very name and the original eight parameters. -/
theorem well (tr : sat ρ trial5.lift.lift.lift)
    (p : M) (hp : sat (ext p ρ) (first path)) (x : Point f ρ) :
    G.W (relation f P ρ) x := by
  rintro ⟨s,xs,fall⟩
  let o := combine f reader (Probes.test f reader P)
  let D := fun y => GuardCut.edge f o ρ y s.val
  have dD : Definable D :=
    app₂ (LabelProfiles.binary (Guard.guarded f o).edge ρ) (dt_var 0) (dt_const s.val)
  obtain ⟨y,ys,minimal⟩ := definableMinimum f P ρ tr p hp dD x xs
  obtain ⟨z,zs,zy⟩ := fall y ys
  exact minimal z zy zs

theorem selectedWell (rd : I.Lines.Reading) (o : Form 13)
    (ctx : SatCtx ρ (rd.qualified (G.UnitPA.Coded.q f o))) :
    ∀ x, G.W (relation f P ρ) x := by
  have sel : SatCtx ρ rd.selected := fun _ h => ctx _ (.tail _ h)
  have tr := soundCtx (G.UnitPA.Coded.selected_trial rd) ρ sel
  obtain ⟨p,hp,_⟩ := TagRecord.marker f o ρ tr (ctx _ (.head _))
  exact well f P ρ tr p hp

#print axioms underNumber
#print axioms definableMinimum
#print axioms well
#print axioms selectedWell
end LTF.TOP2.TagLevel
