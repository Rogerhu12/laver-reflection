import LTF.RULES.SelfInnerCoherence
import LTF.RULES.SelfInnerGen

/-! A positive leaf has an actual persistent marked extension.
Choosing its final bit to be exactly its positive mark is compatible
with the self-instantiation law because the support was saturated.
This supplies genuine universal elimination at every admissible
update, not merely elimination at the current assignment. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next chart atomT changeF assignedF)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {h p s c e i y x v : M}

theorem Live.forceLeaf (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (leaf : Free.Leaf c)
    (forced : Forces p s c e True) :
    ∃ r t, Live (names h) (chart selector) r t ∧
      Free.Includes p s r t ∧ mark r c e := by
  obtain ⟨r,t,large,keep,closed⟩ := selfSaturated live admitted (S c)
  have prefixClosed : SelfClosed r t e c :=
    fun i y small => closed i y (lt_trans small (lt_succ_self c))
  obtain ⟨z,prefixTable⟩ := completeWith large prefixClosed
    (fun _ _ yes no => large.separate admitted yes no)
  have legal : Free.Legal r t c e z (mark r c e) :=
    Free.leafLegal leaf id (fun no yes => large.separate admitted yes no)
  obtain ⟨u,full,old,top⟩ := Free.advance prefixTable.1 legal
  have lowerLaw : SelfExtension.Law c u := by
    intro j a small yes
    exact (old _ (lt_trans (Choice.rightSmall 4 j a) small)).mp
      (prefixTable.2 j a small ((old _ small).mpr yes))
  have law : SelfExtension.Law (S c) u := by
    intro j a small yes
    rcases lt_succ.mp small with low | eq
    · exact lowerLaw j a low yes
    · have atTop : bit u c := eq ▸ yes
      have marked : mark r (atom 4 j a) e := eq.symm ▸ (top.mp atTop)
      have bodySmall : lt a c := eq ▸ Choice.rightSmall 4 j a
      have bodyTable : Compatible r t (S a) e u :=
        ⟨full.atCode (lt_trans (Choice.rightSmall 4 j a) small),
          lowerLaw.restrict (succ_le_of_lt bodySmall)⟩
      exact (closed j a small marked u bodyTable).mpr trivial
  exact ⟨r,t,large,keep,top.mp ((forced.mono keep u ⟨full,law⟩).mpr trivial)⟩

theorem positiveInstance
    (admitted : Assignment.Admissible (names h) e)
    (source : Positive (names h) (chart selector) (atom 4 i y) e)
    (domain : names h x) (next : Next e i x v) :
    Positive (names h) (chart selector) y v := by
  obtain ⟨p,s,live,forced⟩ := positiveIff.mp source
  obtain ⟨r,t,large,_,marked⟩ :=
    live.forceLeaf admitted ⟨i,y,.inr (.inr rfl)⟩ forced
  exact large.instantiateMark marked domain next

theorem instantiate
    (admitted : Assignment.Admissible (names h) e)
    (source : Positive (names h) (chart selector) (atom 4 i y) e)
    (domain : names h x) (changed : Assignment.Change e i x v) :
    Positive (names h) (chart selector) y v := by
  obtain ⟨u,next⟩ := Choice.nextExists e i x
  have small : le u v := le_of_not_lt (fun low => next.2 v low changed)
  exact enlarge (P := True) small (Copy.updates changed next.1)
    (positiveInstance admitted source domain next)

theorem allAt (admitted : Assignment.Admissible (names h) e) :
    Positive (names h) (chart selector) (atom 4 i y) e ↔
      ∀ x, names h x → ∀ v, Assignment.Change e i x v →
        Positive (names h) (chart selector) y v := by
  constructor
  · exact fun source _ domain _ changed => instantiate admitted source domain changed
  · exact fun good => genAt i (fun x domain v next => good x domain v next.1)

theorem eliminate (source : Valid (names h) (chart selector) (atom 4 i y)) :
    Valid (names h) (chart selector) y := by
  intro e admitted
  obtain ⟨x,value⟩ := Diagonal.existsLookup e i
  exact instantiate admitted (source e admitted) (admitted i x value)
    ⟨value,fun _ _ _ read => read⟩

theorem instantiatePA (h i y e x v : Term n) :
    Proof [] (.imp (assignedF h e)
      (.imp (positiveF selector h (atomT 4 i y) e)
        (.imp (Names.Code.domF x h) (.imp (changeF e i x v)
          (positiveF selector h y v))))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_positive,Choice.sat_assigned,Choice.sat_change,
    Names.Code.sat_dom,Choice.val_atom]
  exact fun admitted source domain changed => instantiate admitted source domain changed

theorem universalPA (h i y : Term n) :
    Proof [] (.iff (validF selector h (atomT 4 i y)) (validF selector h y)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_iff,sat_valid,sat_valid,Choice.val_atom]
  exact ⟨eliminate,gen (val ρ i)⟩

#print axioms Live.forceLeaf
#print axioms positiveInstance
#print axioms instantiatePA
#print axioms universalPA
end LTF.RULES.SelfInner
