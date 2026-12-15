import LTF.Transfer.Language.Use
import LTF.Transfer.Language.Erase

/-! The arithmetic language used by EquivAr.

* `total` gives existence and uniqueness in the original graph for
  every legal closed formula. `exactGraph` identifies its ordinary
  part by an independent formation test.
* `allTwo` and `allThree` bind any suitable internal list of parameters
  and give a translation of the resulting sentence. The semantic
  versions `two` and `three` retain the substitution certificate.
* `originalPA` and `packedPA` use the actual verifier and quantify over
  its program number in PA. -/
namespace LTF.Transfer.Language
open LTF.A.Model hiding slot
open LTF.B.FromTape.Translate.Language
open Laver.Arith (Form PA)
open LaverReflection (slot N tag trace)
variable {M : Type} [Ops M]

def ordinary : Form 2 := trace arRule 1 [N 0,slot 0,slot 1] 2

theorem ordinary_iff (p q : M) :
    sat (ext q (ext p Fin.elim0)) ordinary ↔ Answer (num 0) p q := by
  have hn : Sequence.Stable 2 (N 0) := ⟨by intros; rfl⟩
  have ht : Sequence.Stable 2 (tag 1 [N 0,slot 0,slot 1]) :=
    Sequence.stable_tag _ (Sequence.st_more hn (Sequence.st_more
      (Sequence.stable_slot (by decide : 0 < 2))
      (Sequence.st_more (Sequence.stable_slot (by decide : 1 < 2)) Sequence.st_nil)))
  exact checkTape (ext q (ext p Fin.elim0)) ht

theorem answer_iff [IsPA M] (p q : M) :
    Answer (num 0) p q ↔ WellForm p (num 0) ∧ Graph p q := by
  refine ⟨fun a => ⟨a.wellForm,direct a⟩,?_⟩
  rintro ⟨t,g⟩
  obtain ⟨u,a⟩ := t.translate
  rwa [← LTF.B.FromTape.Translate.Language.unique a g]

def ExactGraph : Form 0 := .all (.all (.iff ordinary (.and grammarPair graphPair)))

theorem exactGraph : PA ExactGraph := by
  apply completeness
  intro M ops pa p q
  rw [sat_iff,sat_and,ordinary_iff,answer_iff]
  exact and_congr (legalAt p q).symm Iff.rfl

/-- An equivalence can be applied to a legal source before its translation
has been supplied. The same witness q serves both proof predicates. -/
def OnSentences (P Q : Prf) : Form 0 :=
  .all (.imp (GROWTH.atPair grammarPair (slot 0) (N 0) 1)
    (.ex (.and graphPair (.iff (prov P (slot 1) 2) (prov Q (slot 1) 2)))))

theorem covers (P Q : Prf) : PA (.imp (EquivAr P Q) (OnSentences P Q)) := by
  apply completeness
  intro M ops pa
  rw [sat,equiv_iff]
  intro compare p good
  have legal : WellForm p (num 0) := (legalAt p (num 0)).mp
    ((GROWTH.atPair_iff grammarPair (ext p Fin.elim0) (slot 0) (N 0)).mp good)
  obtain ⟨q,g,_⟩ := translate legal
  apply (sat_ex ..).mpr
  refine ⟨q,(sat_and ..).mpr ⟨g,(sat_iff ..).mpr ?_⟩⟩
  unfold prov LaverReflection.someF
  rw [sat_ex,sat_ex]
  exact compare p q g

theorem onSentences {P Q : Prf} (e : PA (EquivAr P Q)) : PA (OnSentences P Q) :=
  Laver.Arith.Proof.mp (covers P Q) e

#print axioms covers
#print axioms total
#print axioms exactGraph
#print axioms allTwo
#print axioms allThree
#print axioms originalPA
#print axioms packedPA
end LTF.Transfer.Language
