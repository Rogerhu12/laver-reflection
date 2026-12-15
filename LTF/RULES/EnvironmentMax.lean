import LTF.RULES.EnvironmentOrder
import LTF.RULES.DistAgreement

/-! A common admitted assignment is built at every internal coordinate
by selecting the numerically larger of two existing typed values.
The construction never requires a new domain label. -/
namespace LTF.RULES.EnvironmentMax
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Assignment (Admissible)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {h e f v c : M}

def Pick (x y z : M) := (le x y ∧ z = y) ∨ (le y x ∧ z = x)

theorem pick (x y : M) : ∃ z, Pick x y z := by
  by_cases order : lt x y
  · exact ⟨y,.inl ⟨.inl order,rfl⟩⟩
  · exact ⟨x,.inr ⟨le_of_not_lt order,rfl⟩⟩

theorem Pick.left {x y z : M} (chosen : Pick x y z) : le x z := by
  rcases chosen with ⟨order,rfl⟩ | ⟨_,rfl⟩
  · exact order
  · exact le_refl _

theorem Pick.right {x y z : M} (chosen : Pick x y z) : le y z := by
  rcases chosen with ⟨_,rfl⟩ | ⟨order,rfl⟩
  · exact le_refl _
  · exact order

def At (e f v i : M) :=
  ∀ x y, Lookup e i x → Lookup f i y →
    ∃ z, Pick x y z ∧ Lookup v i z

def Sup (e f v : M) := ∀ i, At e f v i

private theorem pickDefined : Definable₃ (Pick (M := M)) := by
  unfold Definable₃ Pick
  exact dp_or
    (dp_and (dp_or (dp_lt (dt_var 0) (dt_var 1)) (dp_eq (dt_var 0) (dt_var 1)))
      (dp_eq (dt_var 2) (dt_var 1)))
    (dp_and (dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))
      (dp_eq (dt_var 2) (dt_var 0)))

private theorem atDefined (e f : M) : Definable₂ (At e f) := by
  unfold Definable₂ At
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact Assignment.dpLookup (dt_const e) (dt_var 3) (dt_var 1)
  apply dp_imp
  · exact Assignment.dpLookup (dt_const f) (dt_var 3) (dt_var 0)
  apply dp_ex
  exact dp_and (app₃ pickDefined (dt_var 2) (dt_var 1) (dt_var 0))
    (Assignment.dpLookup (dt_var 3) (dt_var 4) (dt_var 0))

private def Prefix (e f k v : M) :=
  (∀ i, lt i k → At e f v i) ∧
    ∀ i, le k i → Lookup v i (num 1)

private theorem prefixDefined (e f : M) : Definable₂ (Prefix e f) := by
  unfold Definable₂ Prefix
  apply dp_and
  · apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 1))
      (app₂ (atDefined e f) (dt_var 2) (dt_var 0))
  · apply dp_all
    exact dp_imp
      (dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))
      (Assignment.dpLookup (dt_var 2) (dt_var 0) (dt_const (num 1)))

private theorem prefixExists
    (left : Admissible (names h) e) (right : Admissible (names h) f) (k : M) :
    ∃ v, Admissible (names h) v ∧ Prefix e f k v := by
  let P := fun k => ∃ v, Admissible (names h) v ∧ Prefix e f k v
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    exact dp_and (SelfInner.admittedDef (dt_const h) (dt_var 0))
      (app₂ (prefixDefined e f) (dt_var 1) (dt_var 0))
  apply induction_on k defined
  · exact ⟨num 0,Assignment.admissibleNil (Assignment.defaultDomain h),
      ⟨fun i low => (not_lt_zero i low).elim,fun i _ => Assignment.nilValue i⟩⟩
  · intro k previous
    obtain ⟨v,typed,old⟩ := previous
    obtain ⟨a,ha⟩ := Diagonal.existsLookup e k
    obtain ⟨b,hb⟩ := Diagonal.existsLookup f k
    obtain ⟨z,chosen⟩ := pick a b
    have domain : names h z := by
      rcases chosen with ⟨_,eq⟩ | ⟨_,eq⟩
      · rw [eq]
        exact right k b hb
      · rw [eq]
        exact left k a ha
    obtain ⟨w,change⟩ := Assignment.replaceName k z v
    refine ⟨w,Assignment.preserves typed domain change,?_,?_⟩
    · intro i low x y hx hy
      rcases lt_succ.mp low with earlier | eq
      · obtain ⟨t,picked,read⟩ := old.1 i earlier x y hx hy
        have different : i ≠ k := by
          intro eq
          rw [eq] at earlier
          exact lt_irrefl _ earlier
        exact ⟨t,picked,change.2 i different t read⟩
      · subst i
        refine ⟨z,?_,change.1⟩
        rw [Diagonal.unique hx ha,Diagonal.unique hy hb]
        exact chosen
    · intro i high
      have low : lt k i := lt_of_lt_of_le (lt_succ_self k) high
      have different : i ≠ k := by
        intro eq
        rw [eq] at low
        exact lt_irrefl _ low
      exact change.2 i different (num 1) (old.2 i (.inl low))

theorem common
    (left : Admissible (names h) e) (right : Admissible (names h) f) :
    ∃ v, Admissible (names h) v ∧ Sup e f v := by
  obtain ⟨v,typed,table⟩  := prefixExists left right (add e f)
  refine ⟨v,typed,?_⟩
  intro i
  by_cases small : lt i (add e f)
  · exact table.1 i small
  · have high : le (add e f) i := le_of_not_lt small
    have oldE := SelectorTransport.lookupAbove (le_trans (le_add_right e f) high)
    have oldF := SelectorTransport.lookupAbove (le_trans (le_add_left e f) high)
    intro x y hx hy
    rw [Diagonal.unique hx oldE,Diagonal.unique hy oldF]
    exact ⟨num 1,.inl ⟨le_refl _,rfl⟩,table.2 i high⟩

theorem Sup.left (sup : Sup e f v) : EnvironmentOrder.Below e v := by
  intro i x z hx hz
  obtain ⟨y,hy⟩ := Diagonal.existsLookup f i
  obtain ⟨t,chosen,read⟩ := sup i x y hx hy
  exact Diagonal.unique read hz ▸ chosen.left

theorem Sup.right (sup : Sup e f v) : EnvironmentOrder.Below f v := by
  intro i y z hy hz
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  obtain ⟨t,chosen,read⟩ := sup i x y hx hy
  exact Diagonal.unique read hz ▸ chosen.right

theorem Sup.equalReads {i x : M} (sup : Sup e f v)
    (left : Lookup e i x) (right : Lookup f i x) : Lookup v i x := by
  obtain ⟨z,chosen,read⟩ := sup i x x left right
  rcases chosen with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact read

theorem Sup.agreeLeft (sup : Sup e f v) (same : DistAgreement.Agree c e f) :
    DistAgreement.Agree c e v := by
  intro i free x
  constructor
  · intro read
    exact sup.equalReads read ((same i free x).mp read)
  · intro read
    obtain ⟨y,old⟩ := Diagonal.existsLookup e i
    have target := sup.equalReads old ((same i free y).mp old)
    rw [Diagonal.unique read target]
    exact old

theorem Sup.agreeRight (sup : Sup e f v) (same : DistAgreement.Agree c e f) :
    DistAgreement.Agree c f v :=
  same.symm.trans (sup.agreeLeft same)

#print axioms common
#print axioms Sup.left
#print axioms Sup.agreeLeft
end LTF.RULES.EnvironmentMax
