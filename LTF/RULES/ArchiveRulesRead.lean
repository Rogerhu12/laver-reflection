import LTF.RULES.ArchiveForwardRaw
import LTF.RULES.EqualityCompletion

/-! The actual raw instantiation and equality-substitution inputs are
read in the same archive semantics. These are logical operations on
that reading, and do not identify it with the unchanged H6 Good. -/
namespace LTF.RULES.KeyArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive f a b c d x y : M}

theorem instantiation (certified : NoNegative h e archive) (forward : Forward h e archive)
    (admitted : Assignment.Admissible (names h) f)
    (wf : WF a) (safe : Safe x y a) (run : Subst x y a d) :
    Read h e archive (KeyTruth.instCode x a d) f := by
  apply (implication h e archive (atom 4 x a) d f).mpr
  intro yes
  obtain ⟨z,read⟩ := Diagonal.existsLookup f y
  obtain ⟨g,step⟩ := Assignment.replaceName x z f
  have body := universal certified forward wf yes (admitted y z read) step
  exact (substituted wf safe run ⟨z,read,step⟩).mp body

theorem substitution (certified : NoNegative h e archive)
    (admitted : Assignment.Admissible (names h) f)
    (wf : WF a) (safe : Safe x y a) (run : Subst x y a d) :
    Read h e archive (Norm.substitution x y a d) f := by
  apply (implication h e archive (atom 0 x y) (atom 3 a d) f).mpr
  intro equal
  apply (implication h e archive a d f).mpr
  intro yes
  obtain ⟨z,left⟩ := Diagonal.existsLookup f x
  obtain ⟨w,right⟩ := Diagonal.existsLookup f y
  have same := (equality certified admitted left right).mp equal
  have other : Diagonal.Lookup f y z := same.symm ▸ right
  exact (substituted wf safe run
    (show SubstitutionEnv.Replaces x y f f from
      ⟨z,other,⟨left,fun _ _ _ hit => hit⟩⟩)).mp yes

theorem self (certified : NoNegative h e archive) (forward : Forward h e archive)
    (admitted : Assignment.Admissible (names h) f) (wf : WF a)
    (source : Read h e archive (atom 4 x a) f) : Read h e archive a f := by
  obtain ⟨z,read⟩ := Diagonal.existsLookup f x
  exact universal certified forward wf source (admitted x z read)
    ⟨read,fun _ _ _ hit => hit⟩

theorem modusPonens (major : Read h e archive (atom 3 a b) f)
    (minor : Read h e archive a f) : Read h e archive b f :=
  (implication h e archive a b f).mp major minor

theorem K (h e archive a b f : M) :
    Read h e archive (atom 3 a (atom 3 b a)) f := by
  apply (implication h e archive a (atom 3 b a) f).mpr
  intro yes
  exact (implication h e archive b a f).mpr (fun _ => yes)

theorem Srule (h e archive a b c f : M) :
    Read h e archive
      (atom 3 (atom 3 a (atom 3 b c)) (atom 3 (atom 3 a b) (atom 3 a c))) f := by
  apply (implication h e archive
    (atom 3 a (atom 3 b c)) (atom 3 (atom 3 a b) (atom 3 a c)) f).mpr
  intro major
  apply (implication h e archive (atom 3 a b) (atom 3 a c) f).mpr
  intro minor
  apply (implication h e archive a c f).mpr
  intro argument
  exact modusPonens (modusPonens major argument) (modusPonens minor argument)

theorem contra (h e archive a b f : M) :
    Read h e archive
      (atom 3 (atom 3 (negCode a) (negCode b)) (atom 3 b a)) f := by
  apply (implication h e archive (atom 3 (negCode a) (negCode b)) (atom 3 b a) f).mpr
  intro major
  apply (implication h e archive b a f).mpr
  intro yes
  apply Classical.byContradiction
  intro no
  have denied := modusPonens major ((negation h e archive a f).mpr no)
  exact (negation h e archive b f).mp denied yes

theorem reflexive (certified : NoNegative h e archive)
    (admitted : Assignment.Admissible (names h) f) (x : M) :
    Read h e archive (atom 0 x x) f := by
  obtain ⟨z,read⟩ := Diagonal.existsLookup f x
  exact (equality certified admitted read read).mpr rfl

#print axioms instantiation
#print axioms substitution
#print axioms self
#print axioms modusPonens
#print axioms K
#print axioms Srule
#print axioms contra
end LTF.RULES.KeyArchive
