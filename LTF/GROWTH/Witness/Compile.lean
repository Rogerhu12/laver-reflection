import LTF.GROWTH.Witness.ArPrefix
import LTF.GROWTH.Witness.Reject

/-! Combine the arithmetic translation and the original proof,
retaining the very matrix appearing under the prefix. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.B.FromTape.Translate.ArithmeticSlots (tapeOf)
open LTF.B.FromTape.Witness.Walk.Restricted (Carry compile)
open LTF.I.Translate.PAInd (Derived matrixRow)
open LTF.I.References (Checked)
open LTF.Transfer (Graph Proves)
open LaverReflection (prfTE)
variable {M : Type} [Ops M] [IsPA M] {a p q r : M}

theorem compileOne (g : Graph (sentenceCode r) q) (h : Proves prfTE (sentenceCode r) q)
    (cert : Instantiated p a r) :
    ∃ f d, Derived I.Translate.program (matrixRow r (num 2) f) ∧ Checked d (singleForm f) := by
  obtain ⟨b,c,l,t,s⟩ := tapeOf g
  obtain ⟨body,rfl,more⟩ := t.every s
  obtain ⟨leaf,rfl,last⟩ := t.someAt more
  have cert' : Inst.Cert a (num 2) p (S (S (num 0))) r := by
    rw [← numeral 0,← numeral 1]
    exact cert
  obtain ⟨f,row,scope,link⟩ := compile t last cert'
  have inside : Carry (S (S (num 0))) leaf f := ⟨scope.1,link⟩
  have out := inside.more.finish
  obtain ⟨d,ok⟩ := B.FromTape.Translate.ArithmeticSlots.append h out.1 out.2
  rw [← numeral 0,← numeral 1] at row
  rw [← numeral 0] at ok
  exact ⟨f,d,row,ok⟩

theorem compileBoth (g : Graph (doubleCode r) q) (h : Proves prfTE (doubleCode r) q)
    (cert : Instantiated₃ p a r) :
    ∃ f d, Derived I.Translate.program (matrixRow r (num 3) f) ∧ Checked d (doubleForm f) := by
  obtain ⟨b,c,l,t,s⟩ := tapeOf g
  obtain ⟨body,rfl,more⟩ := t.every s
  obtain ⟨body',rfl,later⟩ := t.someAt more
  obtain ⟨leaf,rfl,last⟩ := t.someAt later
  have cert' : Inst.Cert a (num 2) p (S (S (S (num 0)))) r := by
    rw [← numeral 0,← numeral 1,← numeral 2]
    exact cert
  obtain ⟨f,row,scope,link⟩ := compile t last cert'
  have inside : Carry (S (S (S (num 0)))) leaf f := ⟨scope.1,link⟩
  have out := inside.more.more.finish
  obtain ⟨d,ok⟩ := B.FromTape.Translate.ArithmeticSlots.append h out.1 out.2
  rw [← numeral 0,← numeral 1,← numeral 2] at row
  rw [← numeral 0,← numeral 1] at ok
  exact ⟨f,d,row,ok⟩

#print axioms compileOne
#print axioms compileBoth
end LTF.GROWTH.Witness
