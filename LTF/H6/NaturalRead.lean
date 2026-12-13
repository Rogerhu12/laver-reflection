import LTF.H6.FreeReadback
import LTF.H6.BlockRead
import LTF.H6.Omega

/-! The number returned by the opening consumer really is a numeral.
An actual trial is supplied when eliminating the onNames quantifier. -/
namespace LTF.H6.Binders
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {x v h : M}

/-- Select the interpretations of the finitely indexed variables from
one arbitrary internal valuation. No external list is used as a code. -/
theorem assignmentAt (a : Assignment.Admissible (Tower.names h) v) :
    ∃ θ : Nat → Obj h, Readback.Matches v θ := by
  have existsOne (i : Nat) : ∃ z : Obj h, Diagonal.Lookup v (num i) z.val := by
    obtain ⟨z,w⟩ := Diagonal.existsLookup v (num i)
    exact ⟨⟨z,a _ _ w⟩,w⟩
  exact ⟨fun i => Classical.choose (existsOne i),fun i => Classical.choose_spec (existsOne i)⟩

theorem numeralOf (p : Number x) : ∃ k, x = History.beta k := by
  obtain ⟨_,v,first,d,t⟩ := p
  obtain ⟨θ,matchV⟩ := assignmentAt d
  have val0 := Diagonal.unique first (matchV 0)
  have ok := (Free.Sound.soundBoth (B.ArithGraph.natural (m := 1) 0).body matchV).1 t
  rw [B.ArithGraph.holds_natural] at ok
  rw [val0]
  exact (Omega.inOmega (θ 0)).mp ok

def trialExists : Form 9 := .ex (I.datum.trial.sub (trialArgs 9))

def isNumeral : Form 9 :=
  .ex (.eq (.var 1) (Names.Code.ordT (.num 0) (.var 0)))

theorem numeralPA : Proof [] (.imp trialExists (.imp block.number isNumeral)) := by
  apply I.consequence
  intro N _ _ σ _ a b
  obtain ⟨u,g⟩ := (sat_ex ..).mp a
  have numX : Number (σ 0) := (numberBodyAt (ext u σ)).mp (b u g)
  obtain ⟨k,e⟩ := numeralOf numX
  exact (sat_ex ..).mpr ⟨k,e⟩

theorem uniqueNumeral (x : M) {j k : M} (u : x = History.beta j) (v : x = History.beta k) :
    j = k :=
  (Names.ord_inj (u.symm.trans v)).2

#print axioms numeralOf
#print axioms numeralPA
end LTF.H6.Binders
