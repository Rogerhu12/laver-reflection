import LTF.GROWTH.Input
import LTF.GROWTH.Trial
import LTF.GROWTH.Transfer

/-! The two growth lemmas meet at the same trial. The length may
depend on a proof of totality. The selected threshold is independent
of the later input and the one trial handles all smaller inputs. -/
namespace LTF.GROWTH
open Laver.Arith (PA)
open LaverReflection (prfTE slot)
open LTF.Transfer (Graph Proves)
open LTF.A.Model hiding slot

/-- The substitution certificate ensures that r is a bounded matrix. The
arithmetic translation alone also admits further unbounded quantifiers.
The finite-witness statement needs no assumption of LT. -/
def FiniteWitness : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (p a r q : M),
    Graph (sentenceCode r) q → Proves prfTE (sentenceCode r) q →
      Instantiated p a r → ∃ l : M, lt (num 0) l ∧
        ∀ η : Fin 33 → M, Trial.Realizes η l → ∀ x, Trial.Fits η x →
          ∃ y, lt y (η 26) ∧ Valued r x y

/-- Only this geometric input requires arbitrarily large first returns. -/
def SmallTrial : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], sat (M := M) Fin.elim0 LaverReflection.LT →
    ∀ l : M, lt (num 0) l → ∃ k₀ : M, lt (num 0) k₀ ∧
      ∀ k, le k₀ k → ∀ t, Least k t →
        ∃ η : Fin 33 → M, Trial.Realizes η l ∧ Trial.Fits η k ∧ lt (η 26) t

variable {M : Type} [Ops M]

def Simultaneous (p a : M) :=
  ∃ k₀ : M, lt (num 0) k₀ ∧ ∀ k, le k₀ k → ∃ t, Least k t ∧
    ∀ x, le x k → ∃ y, lt (S y) t ∧ Holds p (pair y (pair x a))

variable [IsPA M] {r p a q : M}

theorem simultaneous (finite : FiniteWitness) (small : SmallTrial)
    (period : sat (M := M) Fin.elim0 LaverReflection.LT)
    (g : Graph (sentenceCode r) q) (d : Proves prfTE (sentenceCode r) q)
    (h : Instantiated p a r) : Simultaneous p a := by
  obtain ⟨l,pos,all⟩ := finite M p a r q g d h
  obtain ⟨k₀,start,room⟩ := small M period l pos
  refine ⟨k₀,start,?_⟩
  intro k hk
  obtain ⟨t,level⟩ := least_of_LT period k
  obtain ⟨η,ok,fit,below⟩ := room k hk t level
  refine ⟨t,level,?_⟩
  intro x hx
  obtain ⟨y,hy,v⟩ := all η ok x (Trial.earlier fit hx)
  exact ⟨y,lt_of_le_of_lt (succ_le_of_lt hy) below,original h v⟩

theorem Simultaneous.totalAt (h : Simultaneous p a) (x : M) :
    ∃ y, Holds p (pair y (pair x a)) := by
  obtain ⟨k₀,_,ok⟩ := h
  obtain ⟨_,_,all⟩ := ok (add k₀ x) (le_add_right _ _)
  obtain ⟨y,_,v⟩ := all x (le_add_left _ _)
  exact ⟨y,v⟩

theorem writeTotal (e : Fin 5 → M) (h : Simultaneous (e 2) (e 1)) :
    sat e (total (slot 2) (slot 3) 5) := by
  intro x
  obtain ⟨y,v⟩ := h.totalAt x
  apply (sat_ex ..).mpr
  exact ⟨y,evalOfHolds (ext y (ext x e)) (slot 2) (slot 3) (slot 5) (slot 6) v⟩

theorem writeEventual (e : Fin 5 → M) (h : Simultaneous (e 2) (e 1)) :
    sat e (eventual (slot 2) (slot 3) 5) := by
  obtain ⟨k₀,pos,ok⟩ := h
  apply (sat_ex ..).mpr
  refine ⟨k₀,(sat_and ..).mpr ⟨pos,?_⟩⟩
  intro k hk
  obtain ⟨t,level,all⟩ := ok k (le_of_not_lt hk)
  let f := ext t (ext k (ext k₀ e))
  apply (sat_ex ..).mpr
  refine ⟨t,(sat_and ..).mpr ⟨(qAt_iff f (slot 6) (slot 7)).mpr level,?_⟩⟩
  intro x hx
  obtain ⟨y,hy,v⟩ := all x (lt_succ.mp hx)
  apply (sat_ex ..).mpr
  exact ⟨y,(sat_and ..).mpr ⟨hy,
    evalOfHolds (ext y (ext x f)) (slot 2) (slot 3) (slot 8) (slot 9) v⟩⟩

theorem pureBound (finite : FiniteWitness) (small : SmallTrial) : PA (Bound prfTE) := by
  apply completeness
  intro A _ _
  rw [Bound,consequence_iff]
  intro period s q g d p a r bound
  let e := ext r (ext a (ext p (ext q (ext s Fin.elim0))))
  obtain ⟨eq,h⟩ := readBinds e bound
  change s = sentenceCode r at eq
  rw [eq] at g d
  have both := simultaneous finite small period g d h
  exact (sat_and ..).mpr ⟨writeTotal e both,writeEventual e both⟩

theorem hugeBound (finite : FiniteWitness) (small : SmallTrial)
    (measures : HUGE.Measures) (choice : HUGE.ChoiceRemoval) :
    PA (Bound HUGE.prfHuge) :=
  boundOf measures choice (pureBound finite small)

#print axioms simultaneous
#print axioms pureBound
#print axioms hugeBound
end LTF.GROWTH
