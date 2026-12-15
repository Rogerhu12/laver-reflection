import LTF.H6.Domain
import LTF.A.HoldsCollection
import LTF.A.Comprehension

/-! Finite prefixes which retain extensions at every later internal cut.
A finite collection argument chooses such a prefix from an inhabited
definable downward-closed table family. No infinite branch is chosen.
This addresses prefix extension only, not the consistency of new masks. -/
namespace LTF.RULES.ExtendibleTables
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → M → Prop} {k l t u v : M}

def Prefix (k t u : M) := ∀ c, lt c k → (bit t c ↔ bit u c)

def Closed (P : M → M → Prop) :=
  ∀ {k l t}, le k l → P l t → P k t

def Extendible (P : M → M → Prop) (k t : M) :=
  ∀ l, le k l → ∃ u, P l u ∧ Prefix k t u

theorem Prefix.refl (k t : M) : Prefix k t t := fun _ _ => Iff.rfl

theorem Prefix.symm (h : Prefix k t u) : Prefix k u t :=
  fun c small => (h c small).symm

theorem Prefix.trans (a : Prefix k t u) (b : Prefix k u v) : Prefix k t v :=
  fun c small => (a c small).trans (b c small)

theorem Prefix.restrict (h : Prefix k t u) (small : le l k) : Prefix l t u :=
  fun c low => h c (lt_of_lt_of_le low small)

theorem prefixDefined (k : M) : Definable₂ (Prefix k (M := M)) := by
  unfold Definable₂ Prefix
  repeat' first
    | apply dp_bit
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem defined (dp : Definable₂ P) : Definable₂ (Extendible P) := by
  unfold Definable₂ Extendible Prefix le
  repeat' first
    | apply app₂ dp
    | apply dp_bit
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_or
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem Extendible.change (h : Extendible P k t) (same : Prefix k t u) :
    Extendible P k u := by
  intro l large
  obtain ⟨v,good,matching⟩ := h l large
  exact ⟨v,good,same.symm.trans matching⟩

theorem Extendible.map (h : Extendible P k t) (use : ∀ l u, P l u → Q l u) :
    Extendible Q k t := by
  intro l large
  obtain ⟨u,good,matching⟩ := h l large
  exact ⟨u,use l u good,matching⟩

theorem Extendible.restrict (closed : Closed P) (h : Extendible P k t)
    (small : le l k) : Extendible P l t := by
  intro n large
  obtain ⟨u,good,matching⟩ := h (add k n) (le_add_right k n)
  exact ⟨u,closed (le_add_left k n) good,matching.restrict small⟩

/-- The candidate codes are bounded by 2^k, even when the internal
interval k is nonstandard. All quantifiers remain inside the PA model. -/
theorem boundedPrefix (dp : Definable₂ P) (closed : Closed P)
    (inhabited : ∀ l, ∃ t, P l t) (k : M) :
    ∃ t, lt t (pow (num 2) k) ∧ Extendible P k t := by
  apply Classical.byContradiction
  intro none
  let limit := pow (num 2) k
  let F := fun t b => lt t limit → ∀ u, P b u → ¬ Prefix k t u
  have df : Definable₂ F := by
    unfold Definable₂ F Prefix
    repeat' first
      | apply app₂ dp
      | apply dp_bit
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_not
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
  have eventually (t : M) : Cutoff.Large (F t) := by
    by_cases small : lt t limit
    · have absent : ¬ Extendible P k t := fun h => none ⟨t,small,h⟩
      have failure : ∃ l, le k l ∧ ∀ u, P l u → ¬ Prefix k t u := by
        apply Classical.byContradiction
        intro noFailure
        apply absent
        intro l large
        apply Classical.byContradiction
        intro noTable
        exact noFailure ⟨l,large,fun u good matching => noTable ⟨u,good,matching⟩⟩
      obtain ⟨l,_,blocked⟩ := failure
      exact ⟨l,fun b higher _ u good => blocked u (closed (le_of_lt higher) good)⟩
    · exact ⟨num 0,fun _ _ yes => (small yes).elim⟩
  obtain ⟨b,blocked⟩ := Cutoff.collect limit F df eventually
  let n := S (add b k)
  have high : lt b n := lt_of_le_of_lt (le_add_right b k) (lt_succ_self _)
  obtain ⟨u,good⟩ := inhabited n
  obtain ⟨t,small,matching⟩ := comprehension
    (P := fun c => bit u c)
    (by unfold Definable; apply dp_bit; apply dt_const; apply dt_var) k
  exact blocked n high t small small u good matching

/-- An actual table, rather than only a numerical prefix code, is
returned at the requested cut. -/
theorem complete (dp : Definable₂ P) (closed : Closed P)
    (inhabited : ∀ l, ∃ t, P l t) (k : M) :
    ∃ t, P k t ∧ Extendible P k t := by
  obtain ⟨u,_,stable⟩ := boundedPrefix dp closed inhabited k
  obtain ⟨t,good,matching⟩ := stable k (le_refl k)
  exact ⟨t,good,stable.change matching⟩

/-- Every extendible prefix has an actual extendible continuation.
The proof applies the same finite argument to tables carrying the
old prefix; arbitrary law tables need not have this property. -/
theorem Extendible.extend (dp : Definable₂ P) (closed : Closed P)
    (stable : Extendible P k t) (l : M) :
    ∃ u, P l u ∧ Prefix k t u ∧ Extendible P l u := by
  let Q := fun n u => P n u ∧ Prefix k t u
  have dq : Definable₂ Q := by
    unfold Definable₂ Q Prefix
    repeat' first
      | apply app₂ dp
      | apply dp_bit
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_and
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
  have cq : Closed Q := fun smaller good => ⟨closed smaller good.1,good.2⟩
  have inhabited (n : M) : ∃ u, Q n u := by
    obtain ⟨u,good,matching⟩ := stable (add k n) (le_add_right k n)
    exact ⟨u,closed (le_add_left k n) good,matching⟩
  obtain ⟨u,good,continued⟩ := complete dq cq inhabited l
  exact ⟨u,good.1,good.2,continued.map (fun _ _ h => h.1)⟩

#print axioms boundedPrefix
#print axioms complete
#print axioms Extendible.extend
end LTF.RULES.ExtendibleTables
