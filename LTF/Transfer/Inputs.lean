import LTF.Transfer.Language.Complete
import LTF.Transfer.Main

/-! Start with a source sentence. Its grammar refers only to the
arithmetic tree. The same unique translation serves all three theories.
In a growth application it suffices to have a proof in any one of them. -/
namespace LTF.Transfer.Inputs
open LTF.A.Model hiding slot
open LTF.GROWTH (atPair atPair_iff)
open LTF.HUGE (prfHuge)
open LaverReflection (N slot eitherF eqn prfTE)
open Laver.Arith (Form PA)
open Language (grammarPair graphPair)

def certified (P : Prf) : Form 2 := prov P (slot 1) 2

def sentences : Form 0 :=
  .all (.imp (atPair grammarPair (slot 0) (N 0) 1)
    (.ex (.and graphPair
      (.and (.all (.imp (atPair graphPair (slot 0) (slot 2) 3)
                     (eqn (slot 1) (slot 2) 3)))
        (.and (.iff (certified prfHuge) (certified prfPlus))
          (.iff (certified prfHuge) (certified prfTE)))))))

def provable : Form 2 :=
  eitherF (prov prfHuge (slot 1))
    (eitherF (prov prfPlus (slot 1)) (prov prfTE (slot 1))) 2

variable {M : Type} [Ops M]

theorem certified_iff (P : Prf) (p q : M) :
    sat (ext q (ext p Fin.elim0)) (certified P) ↔ Proves P p q := by
  unfold certified prov LaverReflection.someF
  rw [sat_ex]
  rfl

theorem provable_iff (p q : M) :
    sat (ext q (ext p Fin.elim0)) provable ↔
      Proves prfHuge p q ∨ Proves prfPlus p q ∨ Proves prfTE p q := by
  let e := ext q (ext p Fin.elim0)
  refine (Sequence.e_or e (prov prfHuge (slot 1))
    (eitherF (prov prfPlus (slot 1)) (prov prfTE (slot 1)))).trans
    (or_congr (certified_iff prfHuge p q) ?_)
  exact (Sequence.e_or e (prov prfPlus (slot 1)) (prov prfTE (slot 1))).trans
    (or_congr (certified_iff prfPlus p q) (certified_iff prfTE p q))

theorem compareAll : PA sentences := by
  apply completeness
  intro A _ _ p legal
  obtain ⟨q,g,unique⟩ := (Language.total_iff.mp (sound (M := A) Language.total Fin.elim0)) p
    ((B.FromTape.Translate.Language.legalAt p (num 0)).mp
      ((atPair_iff grammarPair (ext p Fin.elim0) (slot 0) (N 0)).mp legal))
  apply (sat_ex ..).mpr
  refine ⟨q,(sat_and ..).mpr ⟨g,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · intro v h
    exact unique v ((atPair_iff graphPair (ext v (ext q (ext p Fin.elim0)))
      (slot 0) (slot 2)).mp h)
  · rw [sat_and,sat_iff,sat_iff,certified_iff,certified_iff,certified_iff]
    exact ⟨(equiv_iff ..).mp (sound measures Fin.elim0) p q g,
      (equiv_iff ..).mp (sound arithmetic Fin.elim0) p q g⟩

theorem toHuge [IsPA M] {p q : M} (g : Graph p q)
    (h : sat (ext q (ext p Fin.elim0)) provable) : Proves prfHuge p q := by
  rcases (provable_iff ..).mp h with d|d|d
  · exact d
  · exact ((equiv_iff ..).mp (sound measures Fin.elim0) p q g).mpr d
  · exact ((equiv_iff ..).mp (sound arithmetic Fin.elim0) p q g).mpr d

#check (compareAll : PA sentences)
#print axioms compareAll
#print axioms toHuge
end LTF.Transfer.Inputs
