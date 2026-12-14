import LTF.TOP2.TableGrounded
import LTF.TOP2.TableStepCuts

/-!
# Grounded domains from two literal separation matrices

The first formula checks a legal head with grounded children.
The second is the unchanged entry formula of TableStepCuts.
Both use slots one, two and three for n, V and the syntax bound.
The syntax bound can first be a whole level and then the least
language obtained inside it.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (u u₂ fresh)
variable {α : Type} {r : α → α → Prop} {m : Nat} {n V F B S T : α}

namespace GroundCuts

private def inside (n D : Fin m) :
    Describes m (fun _ r v => ∀ G, Generated r (v n) G → ∀ p, r p (v D) → r p G) := by
  apply Describes.all
  apply Describes.imp
  · exact ⟨LTF.B.EmbeddingFormula.generated (u n) (fresh m),
      fun _ _ _ => holds_generated (u n) (fresh m)⟩
  apply Describes.all
  exact .imp (.mem (fresh (m+1)) (u₂ D)) (.mem (fresh (m+1)) (u (fresh m)))

def grounded (n V F D S : Fin m) :
    Describes m (fun _ r v => Table.Grounded r (v n) (v V) (v F) (v D) (v S)) :=
  .both (StepCuts.reliable n V F D S) (inside n D)

private def child (n V F p : Fin m) :
    Describes m (fun _ r v => ∃ D S, Table.Grounded r (v n) (v V) (v F) D S ∧ r (v p) D) := by
  apply Describes.ex
  apply Describes.ex
  exact .both (grounded (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.mem (u₂ p) (u (fresh m)))

def readyAt (n V F p : Fin m) :
    Describes m (fun _ r v => Table.GroundReady r (v n) (v V) (v F) (v p)) := by
  unfold Table.GroundReady
  apply StepCuts.existsClause
  intro j ρ c
  apply Describes.both
  · exact CutSyntax.valid c (ρ n) (ρ F) (ρ p)
  apply Describes.all
  exact .imp (CutSyntax.uses c u (fresh j)) (child (u (ρ n)) (u (ρ V)) (u (ρ F)) (fresh j))

@[irreducible] def ready : Describes 4 (fun _ r v => Table.GroundReady r (v 1) (v 2) (v 3) (v 0)) :=
  readyAt 1 2 3 0

end GroundCuts

def groundMatrices : List LTF.B.Fm :=
  [GroundCuts.ready.code.body,StepCuts.entries.code.body]

theorem groundMatrices_length : groundMatrices.length = 2 := rfl

def GroundSeparation (r : α → α → Prop) :=
  ∀ p ∈ groundMatrices, LTF.B.Valid r (LTF.B.ZAx.sep p).form

namespace GroundSeparation

theorem domain (h : GroundSeparation r) (n V F : α) :
    G.Row r (fun p => r p F ∧ Table.GroundReady r n V F p) := by
  exact StepCuts.three (r := r) (P := fun _ r n V F p => Table.GroundReady r n V F p)
    GroundCuts.ready (h GroundCuts.ready.code.body (.head _)) n V F F

theorem entries (h : GroundSeparation r) :
    LTF.B.Valid r (LTF.B.ZAx.sep StepCuts.entries.code.body).form :=
  h StepCuts.entries.code.body (.tail _ (.head _))

theorem language (h : GroundSeparation r) (gen : Generated r n F)
    (box : Table.Box r n V F B) : ∃ D, Language r n D := by
  obtain ⟨D,_,lang,_⟩ := groundedCalculation gen box (h.domain n V F)
    (StepCuts.slice (r := r) h.entries n V F)
  exact ⟨D,lang⟩

theorem table (h : GroundSeparation r) (lang : Language r n F)
    (box : Table.Box r n V F B) : ∃ S, FullTable r n V F S :=
  fullTableOfGrounded lang box (h.domain n V F) (StepCuts.slice (r := r) h.entries n V F)

/-- Compare any two calculations wherever their domains meet.
Each is compared to the grounded calculation at the given code.
No separate cut on the overlap of two domains is used. -/
theorem compatible {D E : α} (h : GroundSeparation r) (lang : Language r n F)
    (box : Table.Box r n V F B) (src : Table.Partial r n V F D S)
    (tgt : Table.Partial r n V F E T) (p : α) (hp : r p F) :
    Table.Overlap r n V D S E T p := by
  obtain ⟨A,U,least,g,_⟩ := groundedCalculation lang.1 box (h.domain n V F)
    (StepCuts.slice (r := r) h.entries n V F)
  have ha := lang.2 A least.1 p hp
  have agree := (g.1.2 p ha).2
  intro hd he s hs
  exact (agree D S src ha hd s hs).symm.trans (agree E T tgt ha he s hs)

theorem same (h : GroundSeparation r) (lang : Language r n F)
    (box : Table.Box r n V F B) (src : FullTable r n V F S) (tgt : FullTable r n V F T)
    (p : α) (hp : r p F) : Table.Same r n V S T p :=
  h.compatible lang box src.partialCalc tgt.partialCalc p hp hp hp

end GroundSeparation

/-- At an arbitrary internal width, first obtain one least language
inside the source. Each bound can then be used with that same language
by leastness, without any comparison of the two carriers. -/
theorem tablesOfGroundBoxes {W C : α} (left : Generated r n V) (right : Generated r n W)
    (src : Table.Box r n V V B) (tgt : Table.Box r n W W C) (h : GroundSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  obtain ⟨F,lang⟩ := h.language left src
  have a : Table.Box r n V F B :=
    fun p s hp hs => src p s (lang.2 V left p hp) hs
  have b : Table.Box r n W F C :=
    fun p s hp hs => tgt p s (lang.2 W right p hp) hs
  obtain ⟨S,source⟩ := h.table lang a
  obtain ⟨T,target⟩ := h.table lang b
  exact ⟨F,S,T,lang,source,target⟩

#print axioms GroundCuts.ready
#print axioms groundMatrices_length
#print axioms GroundSeparation.language
#print axioms GroundSeparation.table
#print axioms GroundSeparation.compatible
#print axioms GroundSeparation.same
#print axioms tablesOfGroundBoxes
end LTF.TOP2
