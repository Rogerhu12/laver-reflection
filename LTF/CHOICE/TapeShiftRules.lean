import LTF.CHOICE.TapeElementaryInside
import LTF.CHOICE.ImageFormula

namespace LTF.CHOICE.Shift
open G TOP2
open TOP2.RangeCut (Inside Point)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_partial components)
open LTF.H6.Atomic (Tagged Node)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
variable {A C l k ω e : X}

variable {j : X → Y} (h : Elementary r s j)
include h

theorem pair (p x y : X) : OP r x y p ↔ OP s (j x) (j y) (j p) := by
  let a := fun i : Nat => if i = 0 then p else if i = 1 then x else y
  have d := h a (B.ArithGraph.orderedPair (m := 3) 0 1 2).body
  rw [B.ArithGraph.holds_pair,B.ArithGraph.holds_pair] at d
  exact d

theorem entry (f x y : X) : Reads r f x y ↔ Reads s (j f) (j x) (j y) := by
  let a := fun i : Nat => if i = 0 then f else if i = 1 then x else y
  have d := h a (B.ArithGraph.entry (m := 3) 0 1 2).body
  rw [B.ArithGraph.holds_entry,B.ArithGraph.holds_entry] at d
  exact d

theorem maps (f x y : X) : MapsTo r f x y ↔ MapsTo s (j f) (j x) (j y) := by
  let a := fun i : Nat => if i = 0 then f else if i = 1 then x else y
  have d := h a (B.EmbeddingFormula.mapsTo (m := 3) 0 1 2).body
  rw [H6.FiniteGraph.holds_maps,H6.FiniteGraph.holds_maps] at d
  rw [mapsTo_iff,mapsTo_iff]
  exact d

theorem language (n F : X) : Language r n F ↔ Language s (j n) (j F) := by
  let a := fun i : Nat => if i = 0 then n else F
  have d := h a (B.EmbeddingFormula.language (m := 2) 0 1).body
  rw [holds_language,holds_language] at d
  exact d

theorem table (n V F S : X) :
    FullTable r n V F S ↔ FullTable s (j n) (j V) (j F) (j S) := by
  let a := fun i : Nat => if i = 0 then n else if i = 1 then V else if i = 2 then F else S
  have d := h a (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3).body
  rw [holds_tarski,holds_tarski] at d
  exact d

omit h in
theorem tableUp (lim : Limit r l) (stage : RankStage r l A) (n V F S : Point r A)
    (g : Language r n.val F.val) (d : FullTable (Inside r A) n V F S) :
    FullTable r n.val V.val F.val S.val := by
  have outer := Scheme.stageIff.mpr stage
  have cl := (rankBound lim outer).closed
  have low := fun t => assignmentsInStage (s := t) lim outer n.property V.property
  have part := (inside_partial cl n V F F S low).mp d.partialCalc
  refine part.complete g.1 ?_ (fun _ m => m)
  intro w m
  let W : Point r A := ⟨w,cl _ S.property _ m⟩
  obtain ⟨p,t,a,u,k⟩ := d.1 W m
  exact ⟨p.val,t.val,a,(inside_maps cl t n V).mp u,(inside_pair cl W p t).mp k⟩

#print axioms tableUp
end LTF.CHOICE.Shift
