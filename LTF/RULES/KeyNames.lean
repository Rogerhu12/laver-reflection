import LTF.H6.Aliases
import LTF.RULES.SubstitutionEnv

/-! Environment-independent names for a common syntax table. Protected
names retain a tagged index; free names carry a differently tagged
actual lookup value. -/
namespace LTF.RULES.Key
open Laver.Arith
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Choice (lookupF sat_lookup)
open Names.Code (digit sat_digit alt sat_alt)
variable {M : Type} [Ops M] {n : Nat}

def boundKey (i : M) := pair (num 0) i
def freeKey (z : M) := pair (num 1) z

def Index (u e i k : M) :=
  (bit u i ∧ k = boundKey i) ∨
    (¬ bit u i ∧ ∃ z, Lookup e i z ∧ k = freeKey z)

def boundT (i : Term n) := B.Internal.pairT (.num 0) i
def freeT (z : Term n) := B.Internal.pairT (.num 1) z

def indexF (u e i k : Term n) : Form n :=
  alt (.and (digit u i) (.eq k (boundT i)))
    (.and (.neg (digit u i)) (.ex (.and
      (lookupF e.lift i.lift (.var 0)) (.eq k.lift (freeT (.var 0))))))

def Outside (u e f : M) :=
  ∀ i, ¬ bit u i → ∀ z, Lookup e i z ↔ Lookup f i z

def Inside (u e f : M) :=
  ∀ i, bit u i → ∀ z, Lookup e i z ↔ Lookup f i z

variable [IsPA M] {u v e f i j k z : M}

theorem val_bound (ρ : Fin n → M) (i : Term n) :
    val ρ (boundT i) = boundKey (val ρ i) := by
  rw [boundT,B.HeadCheck.valPair]
  rfl

theorem sat_index (ρ : Fin n → M) (u e i k : Term n) :
    sat ρ (indexF u e i k) ↔ Index (val ρ u) (val ρ e) (val ρ i) (val ρ k) := by
  simp only [indexF,boundT,freeT,sat_alt,sat_and,sat_ex,sat,sat_digit,sat_lookup,
    B.HeadCheck.valPair,val_lift,val]
  <;> rfl

theorem indexExists (u e i : M) : ∃ k, Index u e i k := by
  by_cases hidden : bit u i
  · exact ⟨boundKey i,.inl ⟨hidden,rfl⟩⟩
  · obtain ⟨z,hz⟩ := Diagonal.existsLookup e i
    exact ⟨freeKey z,.inr ⟨hidden,z,hz,rfl⟩⟩

theorem bound_inj {i j : M} (h : boundKey i = boundKey j) : i = j :=
  (pair_inj h).2

theorem free_inj {z w : M} (h : freeKey z = freeKey w) : z = w :=
  (pair_inj h).2

theorem disjoint (i z : M) : boundKey i ≠ freeKey z :=
  fun h => Nat.zero_ne_one (num_inj.mp (pair_inj h).1)

theorem Index.unique {a b : M} (left : Index u e i a) (right : Index u e i b) : a = b := by
  rcases left with ⟨hidden,rfl⟩ | ⟨visible,z,hz,rfl⟩
  · rcases right with ⟨_,rfl⟩ | ⟨visible,_,_,_⟩
    · rfl
    · exact (visible hidden).elim
  · rcases right with ⟨hidden,_⟩ | ⟨_,w,hw,rfl⟩
    · exact (visible hidden).elim
    · rw [Diagonal.unique hz hw]

theorem Index.move (scope : Norm.EqualScope u v) (same : Outside u e f)
    (h : Index u e i k) : Index v f i k := by
  rcases h with ⟨hidden,eq⟩ | ⟨visible,z,hz,eq⟩
  · exact .inl ⟨(scope i).mp hidden,eq⟩
  · exact .inr ⟨fun hit => visible ((scope i).mpr hit),z,(same i visible z).mp hz,eq⟩

theorem Outside.more (same : Outside u e f) (adds : Aliases.Adds u i v) : Outside v e f :=
  fun j visible z => same j (fun hit => visible ((adds j).mpr (.inl hit))) z

theorem Outside.changed (hidden : bit u i) (step : Assignment.Change e i z f) :
    Outside u e f := by
  intro j visible a
  have ne : j ≠ i := fun eq => visible (eq.symm ▸ hidden)
  exact (SubstitutionEnv.away step ne).symm

theorem Inside.zero (e f : M) : Inside (num 0) e f :=
  fun i hidden _ => (not_lt_zero _ (Names.bit_lt hidden)).elim

theorem Inside.refl (u e : M) : Inside u e e := fun _ _ _ => Iff.rfl

theorem Inside.symm (same : Inside u e f) : Inside u f e :=
  fun i hidden z => (same i hidden z).symm

theorem Inside.updated {e' f' : M}
    (same : Inside u e f) (adds : Aliases.Adds u i v)
    (left : Assignment.Change e i z e') (right : Assignment.Change f i z f') :
    Inside v e' f' := by
  intro j hidden a
  by_cases ji : j = i
  · subst j
    exact ⟨fun h => Diagonal.unique left.1 h ▸ right.1,
      fun h => Diagonal.unique right.1 h ▸ left.1⟩
  · have old := ((adds j).mp hidden).resolve_right ji
    exact (SubstitutionEnv.away left ji).trans
      ((same j old a).trans (SubstitutionEnv.away right ji).symm)

theorem Index.reads (same : Inside u e f)
    (left : Index u e i k) (right : Index u f j k) :
    ∀ z, Lookup e i z ↔ Lookup f j z := by
  rcases left with ⟨hidden,rfl⟩ | ⟨visible,a,ha,rfl⟩
  · rcases right with ⟨_,eq⟩ | ⟨_,b,_,eq⟩
    · have names : i = j := bound_inj eq
      subst j
      exact same i hidden
    · exact (disjoint i b eq).elim
  · rcases right with ⟨_,eq⟩ | ⟨_,b,hb,eq⟩
    · exact (disjoint j a eq.symm).elim
    · obtain rfl := free_inj eq
      intro z
      exact ⟨fun hz => Diagonal.unique ha hz ▸ hb,
        fun hz => Diagonal.unique hb hz ▸ ha⟩

#print axioms indexExists
#print axioms Index.reads
#print axioms Inside.updated
end LTF.RULES.Key
