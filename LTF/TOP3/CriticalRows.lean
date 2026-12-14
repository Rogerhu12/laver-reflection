import LTF.TOP3.Unit
import LTF.TOP3.Pack
import LTF.TOP3.BuildHistory
import LTF.TOP3.Internal
import LTF.TOP3.StageExtend

/-!
The eleven rank and critical separation matrices suffice after
the full tables have been constructed. The empty object is obtained
from a transitive cover by minimality. Its particular representative
need not be selected in advance.
-/
namespace LTF.TOP3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B.ArithGraph (Entry InOmega)
open LTF.D.Internal.Supply (hide)
open LTF.TOP2.Interface (Histories)
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {R : Reading a ρ r} {m h : M} {θ : Nat → α}

theorem Unit.Steps.actionAt (T : Unit.Steps R m (θ 5))
    (cuts : Stage.Cuts r) (extn : Unit.Extensional r)
    (rows : G.Rows r) (reg : Stage.Minimal r)
    (t : R.History h m (θ 0)) (H : Histories r θ)
    (maps : H6.FiniteGraph.Maps r (θ 5) (θ 3) (θ 4))
    (tables : Enumerate.Tables r (θ 5) (θ 3) (θ 4)) :
    R.Action (θ 0) (θ 1) (θ 5) := by
  obtain ⟨z,_,empty⟩ := t.first
  have put := Critical.adjoin rows
  let k := G.Numerals.ofExists ⟨z,empty⟩ put
  obtain ⟨Y,indexed,shift,edge,cl,init⟩ :=
    T.initial z cuts extn reg (Stage.notSelf reg rows)
  have go := Enumerate.separator k maps tables
  have src := Reading.stageClosed H.source H.left.1.1
  have tgt := Reading.stageClosed H.target H.right.1.1
  have low := Stage.belowAt cuts reg extn H.left.1 H.source
  obtain ⟨u,cut,ord⟩ := Stage.ordinalCutAt cuts reg extn cl
  have e0 := shift (num 0) (zero_le m)
  have v := Reading.domainAt maps e0
  have uv := Reading.underStage H.source v (fun x hx => ((cut x).mp hx).1)
  have moved : ¬ Entry r (θ 5) u u := by
    intro d
    obtain ⟨image,_⟩ := Separator.cutAcross src tgt go v uv (maps.2 _ _ e0)
      (maps.2 _ _ d) e0 d cut ord
    obtain ⟨b,up,ob,out⟩ := Guard.gain k maps tables src tgt e0 edge init
    exact out ((cut b).mp ((image b).mpr ⟨up,ob⟩)).1
  obtain ⟨x,first,small⟩ := Stage.firstMovedAt cuts reg H.left.1.1
    (low _ uv ord) ord moved
  exact Reading.localAction t indexed put (fun _ _ g => extn g)
    H.source H.left.1.1 tgt low maps go shift
    (Enumerate.inside k maps tables src tgt) cut ord first small

theorem Stage.emptyAt (rows : G.Rows r) (reg : Stage.Minimal r) (a : α) :
    ∃ z, ∀ x, ¬ r x z := by
  obtain ⟨t,k,closed⟩ := rows.cover a
  obtain ⟨z,d,g⟩ := reg t ⟨a,k⟩
  exact ⟨z,fun x e => g x e (closed z d x e)⟩

namespace Reading
variable (D : Reading a ρ r)

theorem fromStepsAt {l t V W e : α}
    (boundary : D.Boundary W)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) (order : r l t)
    (source : H6.Rank.Stage r l V) (target : H6.Rank.Stage r t W)
    (maps : H6.FiniteGraph.Maps r e V W) (widths : Matrix.Widths r e V W)
    (cuts : Stage.Cuts r) (extn : Unit.Extensional r)
    (rows : G.Rows r) (reg : Stage.Minimal r) (step : Unit.Steps D (ρ 0) e) :
    sat ρ (hide 8 6 (Top.body a)) := by
  obtain ⟨h,K,hist⟩ := D.adjoinHistory (ρ 0) (Stage.emptyAt rows reg V) (Critical.adjoin rows)
  let θ := snoc 5 (snoc 4 (snoc 3 (snoc 2 (snoc 1 (fun _ => K) l) t) V) W) e
  have H : Histories r θ := ⟨left,right,source,target⟩
  have action := Unit.Steps.actionAt (θ := θ) step cuts extn rows reg hist H maps widths
  exact D.hide_iff.mpr ⟨h,K,l,t,V,W,e,hist,boundary,D.inOmega hist,left,right,
    above,order,source,target,maps,widths,D.ofAction hist action⟩

end Reading

#print axioms Unit.Steps.actionAt
#print axioms Reading.fromStepsAt
end LTF.TOP3
