import LTF.RULES.SeedDistribution
import LTF.RULES.KeyRelease

/-! A definable seed that depends only on actual value keys remains
key-invariant after rebuilding one fixed binder. The proof releases
both protected bodies at the same actual update before descending. -/
namespace LTF.RULES.SeedAlignment
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open DistFresh (Except)
open BinderEval (Own exceptRefl)
open GenericBinder
open SeedFilter (Table AllBody)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f g c d key k t : M}
variable {seed : M → M → Prop}

def KeyInvariant (seed : M → M → Prop) :=
  ∀ c d f g key, WF c → WF d →
    Key.Graph (num 0) f c key → Key.Graph (num 0) g d key →
      (seed c f ↔ seed d g)

theorem seedSame (stable : KeyInvariant seed)
    (wc : WF c) (wd : WF d)
    (left : Key.Graph (num 0) f c key) (right : Key.Graph (num 0) g d key) :
    seed c f ↔ seed d g := stable c d f g key wc wd left right

theorem ofReading {P : M → Prop}
    (read : ∀ c f key, WF c → Key.Graph (num 0) f c key → (seed c f ↔ P key)) :
    KeyInvariant seed :=
  fun c d f g key wc wd left right =>
    (read c f key wc left).trans (read d g key wd right).symm

theorem freshSeed (stable : KeyInvariant seed) (i : M) :
    SeedDistribution.FreshSeed seed i := by
  intro c f g wf absent same
  obtain ⟨z,read⟩ := Diagonal.existsLookup g i
  have step : Assignment.Change f i z g :=
    ⟨read,fun j ne y hit => (same j ne y).mp hit⟩
  obtain ⟨p,left⟩ := Key.total f c (num 0)
  obtain ⟨q,right⟩ := Key.total g c (num 0)
  have equal := Key.absentChange wf absent step left right
  rw [← equal] at right
  exact seedSame stable wf wf left right

theorem notOwnEq (i j a : M) : ¬ Own i (atom 0 j a) := by
  rintro ⟨b,eq⟩
  have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj eq).1
  omega

theorem notOwnMem (i j a : M) : ¬ Own i (atom 1 j a) := by
  rintro ⟨b,eq⟩
  have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj eq).1
  omega

private theorem notOwnAll {j a : M} (different : j ≠ i) :
    ¬ Own i (atom 4 j a) := by
  rintro ⟨b,eq⟩
  exact different (pair_inj (pair_inj eq).2).1

theorem sameKey (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (wc : WF c) (wd : WF d) (smallC : lt c k) (smallD : lt d k)
    (sameF : Except i e f) (sameG : Except i e g)
    (left : Key.Graph (num 0) f c key) (right : Key.Graph (num 0) g d key) :
    Eval seed i t f c ↔ Eval seed i t g d := by
  let R := fun c => ∀ d f g key, WF c → WF d → lt c k → lt d k →
    Except i e f → Except i e g →
    Key.Graph (num 0) f c key → Key.Graph (num 0) g d key →
      (Eval seed i t f c ↔ Eval seed i t g d)
  have dp : Definable R := by
    unfold Definable R DistFresh.Except
    repeat' first
      | apply app₁ NormImages.wfDefined
      | apply app₄ Key.defGraph
      | apply app₄ (evalDefined defined)
      | apply Assignment.dpLookup
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
  suffices R c from this d f g key wc wd smallC smallD sameF sameG left right
  apply strong_induction_on c dp
  intro c ih d f g key wc wd smallC smallD sameF sameG left right
  obtain ⟨j,a,kind⟩ := RawTree.wfCases wc
  rcases kind with rfl | rfl | ⟨rfl,wj⟩ | ⟨rfl,wj,wa⟩ | ⟨rfl,wa⟩
  · obtain ⟨q,r,rfl,_,_⟩ := left.eq
    obtain ⟨m,n,rfl,_,_⟩ := right.outputEq
    exact (evalOther defined ⟨j,a,.inl rfl⟩ (notOwnEq i j a)).trans
      ((seedSame stable wc wd left right).trans
        (evalOther defined ⟨m,n,.inl rfl⟩ (notOwnEq i m n)).symm)
  · obtain ⟨q,r,rfl,_,_⟩ := left.mem
    obtain ⟨m,n,rfl,_,_⟩ := right.outputMem
    exact (evalOther defined ⟨j,a,.inr (.inl rfl)⟩ (notOwnMem i j a)).trans
      ((seedSame stable wc wd left right).trans
        (evalOther defined ⟨m,n,.inr (.inl rfl)⟩ (notOwnMem i m n)).symm)
  · obtain ⟨q,rfl,child⟩ := left.neg
    obtain ⟨m,rfl,other⟩ := right.outputNeg
    have body := ih j (Choice.negSmall j) m f g q wj (DistFresh.wfNegChild wd)
      (lt_trans (Choice.negSmall j) smallC) (lt_trans (Choice.negSmall m) smallD)
      sameF sameG child other
    exact (evalNeg defined j).trans ((not_congr body).trans (evalNeg defined m).symm)
  · obtain ⟨q,r,rfl,first,second⟩ := left.imp
    obtain ⟨m,n,rfl,otherFirst,otherSecond⟩ := right.outputImp
    have target := DistFresh.wfImpChildren wd
    have firstSame := ih j (Choice.leftSmall 3 j a) m f g q wj target.1
      (lt_trans (Choice.leftSmall 3 j a) smallC)
      (lt_trans (Choice.leftSmall 3 m n) smallD) sameF sameG first otherFirst
    have secondSame := ih a (Choice.rightSmall 3 j a) n f g r wa target.2
      (lt_trans (Choice.rightSmall 3 j a) smallC)
      (lt_trans (Choice.rightSmall 3 m n) smallD) sameF sameG second otherSecond
    exact (evalImp defined j a).trans
      ((imp_congr firstSame secondSame).trans (evalImp defined m n).symm)
  · obtain ⟨v,q,rfl,adds,child⟩ := left.all
    obtain ⟨b,v',rfl,adds',other⟩ := right.outputAll
    by_cases atBinder : j = i
    · subst j
      have moved := other.changeScope (fun x => (adds' x).trans (adds x).symm)
      have bodies (w : M) (sameW : Except i e w) :
          Eval seed i t w a ↔ Eval seed i t w b := by
        obtain ⟨z,read⟩ := Diagonal.existsLookup w i
        have firstStep : Assignment.Change f i z w :=
          ⟨read,fun j ne y hit => (sameW j ne y).mp ((sameF j ne y).mpr hit)⟩
        have secondStep : Assignment.Change g i z w :=
          ⟨read,fun j ne y hit => (sameW j ne y).mp ((sameG j ne y).mpr hit)⟩
        obtain ⟨r,firstGraph⟩ := Key.total w a (num 0)
        obtain ⟨s,secondGraph⟩ := Key.total w b (num 0)
        have equal := Key.release wa adds firstStep secondStep child moved firstGraph secondGraph
        rw [← equal] at secondGraph
        exact ih a (Choice.rightSmall 4 i a) b w w r wa (NormImages.wfAll wd)
          (lt_trans (Choice.rightSmall 4 i a) smallC)
          (lt_trans (Choice.rightSmall 4 i b) smallD) sameW sameW firstGraph secondGraph
      have universals : AllBody seed h i e t a ↔ AllBody seed h i e t b := by
        constructor
        · intro every w sameW admitted
          exact (bodies w sameW).mp (every w sameW admitted)
        · intro every w sameW admitted
          exact (bodies w sameW).mpr (every w sameW admitted)
      have bits := (table.2.2.1 a smallC).trans
        (universals.trans (table.2.2.1 b smallD).symm)
      exact (evalOwn defined ⟨a,rfl⟩).trans (bits.trans (evalOwn defined ⟨b,rfl⟩).symm)
    · exact (evalOther defined ⟨j,a,.inr (.inr rfl)⟩ (notOwnAll atBinder)).trans
        ((seedSame stable wc wd left right).trans
          (evalOther defined ⟨j,b,.inr (.inr rfl)⟩ (notOwnAll atBinder)).symm)

theorem aligned (defined : Definable₂ seed) (stable : KeyInvariant seed)
    (table : Table seed h i e k t)
    (wc : WF c) (wd : WF d) (smallC : lt c k) (smallD : lt d k)
    (left : Key.Graph (num 0) e c key) (right : Key.Graph (num 0) e d key) :
    bit t c ↔ bit t d :=
  (table.read smallC).trans
    ((sameKey defined stable table wc wd smallC smallD (exceptRefl i e) (exceptRefl i e)
      left right).trans (table.read smallD).symm)

#print axioms sameKey
#print axioms aligned
end LTF.RULES.SeedAlignment
