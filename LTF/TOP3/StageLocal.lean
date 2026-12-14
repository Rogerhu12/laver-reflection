import LTF.TOP3.StageExtend
import LTF.TOP3.Local

/-!
# Identifying a stage with the whole selected object

The ambient graph obtained by separation has a last value Z contained
in U. If any element of U were missing, a minimal one x would satisfy
x ⊆ Z. Reflect a stage bounding x back into U. Its index is strictly
below the final index, so the subset clause puts x in Z.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph (InOmega)
open LTF.H6.Rank (SubsetOf)
open LTF.TOP3.Reading (underStage)
variable {α : Type} {r : α → α → Prop} {V W U i : α}

def ReflectsBound (r : α → α → Prop) (U : α) :=
  ∀ x, r x U → (∃ j Y, G.Ordinal r j ∧ H6.Rank.Stage r j Y ∧ SubsetOf r x Y) →
    ∃ j Y, r j U ∧ r Y U ∧ G.Ordinal r j ∧ H6.Rank.Stage r j Y ∧ SubsetOf r x Y

def ReflectsMember (r : α → α → Prop) (U : α) :=
  ∀ x, r x U → (∃ j Y, G.Ordinal r j ∧ H6.Rank.Stage r j Y ∧ r x Y) →
    ∃ j Y, r j U ∧ r Y U ∧ G.Ordinal r j ∧ H6.Rank.Stage r j Y ∧ r x Y

structure Tests (r : α → α → Prop) (U : α) : Prop where
  stage : ReflectsStage r U
  bound : ReflectsBound r U
  member : ReflectsMember r U

def ContainsOmega (r : α → α → Prop) (U : α) :=
  ∃ w, r w U ∧ G.Ordinal r w ∧ ∀ i, r i w ↔ InOmega r i

variable (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (cuts : Cuts r)
  (reg : Minimal r) (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
  (rows : G.Rows r)

include cuts reg extn rows in
theorem recoverAt (cl : G.Closed r U) (full : Full r U) (read : Tests r U)
    (cut : Separator.Cut r U i) (ord : G.Ordinal r i) : H6.Rank.Stage r i U := by
  obtain ⟨Z,zu,st⟩ := atCutWithCuts cuts reg extn rows cut ord full read.stage
  have uz : SubsetOf r U Z := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨x,xu,no,sub⟩ := gapAt cuts reg cl missing
    obtain ⟨j,Y,ju,_,oj,small,xy⟩ := read.bound x xu ⟨i,Z,ord,st,sub⟩
    have yz := growAt cuts reg extn (Critical.adjoin rows) ord st ((cut j).mpr ⟨ju,oj⟩) small
    exact no (underStage st yz xy)
  have same : Z = U := extn (fun z => ⟨zu z,uz z⟩)
  exact same ▸ st

include sep reg extn rows in
theorem recover (cl : G.Closed r U) (full : Full r U) (read : Tests r U)
    (cut : Separator.Cut r U i) (ord : G.Ordinal r i) : H6.Rank.Stage r i U :=
  recoverAt (Cuts.ofAll sep) reg extn rows cl full read cut ord

include cuts reg extn rows in
theorem identifyAt (cl : G.Closed r U) (full : Full r U) (read : Tests r U)
    (ne : ∃ x, r x U) :
    ∃ i, Separator.Cut r U i ∧ G.Limit r i ∧ H6.Rank.Stage r i U := by
  obtain ⟨l,cut,o⟩ := ordinalCutAt cuts reg extn cl
  have st := recoverAt cuts reg extn rows cl full read cut o
  refine ⟨l,cut,⟨o,?_,?_⟩,st⟩
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨j,_,ju,_,oj,_⟩ := read.member x hx ⟨l,U,o,st,hx⟩
    exact fun e => e j ((cut j).mpr ⟨ju,oj⟩)
  · intro x xl
    obtain ⟨xu,ox⟩ := (cut x).mp xl
    obtain ⟨j,Y,ju,_,oj,small,xy⟩ := read.member x xu ⟨l,U,o,st,xu⟩
    exact ⟨j,(cut j).mpr ⟨ju,oj⟩,belowAt cuts reg extn oj small x xy ox⟩

include sep reg extn rows in
theorem identify (cl : G.Closed r U) (full : Full r U) (read : Tests r U)
    (ne : ∃ x, r x U) :
    ∃ i, Separator.Cut r U i ∧ G.Limit r i ∧ H6.Rank.Stage r i U :=
  identifyAt (Cuts.ofAll sep) reg extn rows cl full read ne

#print axioms recover
#print axioms identify
end LTF.TOP3.Stage
