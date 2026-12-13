import LTF.A.AssignmentAccess

/-! Assignment changes in arbitrary PA models. Every challenge uses a
single bounded set of list codes, closed under all of its updates.
The default outside a list is the name one, as in Endpoint.Signs. -/
namespace LTF.LZ
open LTF.A.Model

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def Value (e i x : M) : Prop :=
  ¬ Gets e i x → (¬ ∃ y, Gets e i y) ∧ x = num 1

def Update (e i x v : M) : Prop :=
  Value v i x ∧ ∀ j, j ≠ i → ∀ y, Value e j y → Value v j y

theorem valueTotal (e i : M) : ∃ x, Value e i x := by
  by_cases h : ∃ x, Gets e i x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,fun n => (n hx).elim⟩
  · exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

variable [IsPA M]

theorem valueUnique {e i x y : M} (h : Value e i x) (g : Value e i y) : x = y := by
  by_cases a : Gets e i x
  · by_cases b : Gets e i y
    · exact gets_unique a b
    · exact ((g b).1 ⟨x,a⟩).elim
  · obtain ⟨none,hx⟩ := h a
    exact hx.trans (g (fun b => none ⟨y,b⟩)).2.symm

namespace Assignments

private theorem nextValue {u j y : M} (x : M) (h : Value u j y) :
    Value (pair x u) (S j) y := by
  intro no
  obtain ⟨none,e⟩ := h (fun g => no (gets_next x g))
  refine ⟨?_,e⟩
  rintro ⟨v,t,_,hd⟩
  have tail := drops_cons_iff.mp hd
  exact none ⟨v,t,lt_of_lt_of_le (snd_lt_pair v t) (lt_succ.mp tail.2.1),tail⟩

/-- A cell whose value is at most C uses at most C+1 binary digits. -/
def capacity (C n : M) := pow (num 2) (mul (S C) n)

private theorem room {C n x u : M} (hx : le x C) (hu : lt u (capacity C n)) :
    lt (pair x u) (capacity C (S n)) := by
  have step : capacity C (S n) =
      mul (pow (num 2) C) (mul (num 2) (capacity C n)) := by
    unfold capacity
    rw [mul_succ,add_comm (mul (S C) n),pow_add,pow_succ,mul_assoc]
  have small : lt (S (mul (num 2) u)) (mul (num 2) (capacity C n)) := by
    rw [two_mul,two_mul,← succ_add]
    exact lt_of_le_of_lt (add_le_add_right (succ_le_of_lt hu) u) (add_lt_add_left hu _)
  rw [step]
  exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_two hx) _)
    (mul_lt_mul_of_pos_left small (two_pow_pos _))

/-- Pack a definable choice for a segment starting at j. The induction
variable is the segment length. The tail starts at j+1, so no reversal
of a nonstandard list or external recursion on its length is needed. -/
private theorem packSegment (F : M → M → Prop) (dF : Definable₂ F) (C : M)
    (total : ∀ j, ∃ y, le y C ∧ F j y) (n : M) :
    ∀ j, ∃ u, lt u (capacity C n) ∧ ∀ k, ∃ y, Value u k y ∧
      (lt k n → F (add j k) y) ∧ (¬ lt k n → y = num 1) := by
  let P := fun l : M => ∀ j, ∃ u, lt u (capacity C l) ∧ ∀ k, ∃ y, Value u k y ∧
      (lt k l → F (add j k) y) ∧ (¬ lt k l → y = num 1)
  have dp : Definable P := by
    unfold P capacity Value Gets Drops DropClosed mark bit pair S
    definable
  change P n
  apply induction_on n dp
  · intro j
    refine ⟨num 0,two_pow_pos _,?_⟩
    intro k
    refine ⟨num 1,?_,fun h => (not_lt_zero k h).elim,fun _ => rfl⟩
    intro _
    refine ⟨?_,rfl⟩
    rintro ⟨_,t,ht,_⟩
    exact not_lt_zero t ht
  · intro l ih j
    obtain ⟨x,hx,fx⟩ := total j
    obtain ⟨u,hu,read⟩ := ih (S j)
    refine ⟨pair x u,room hx hu,?_⟩
    intro k
    rcases zero_or_succ k with rfl|⟨t,rfl⟩
    · refine ⟨x,fun no => (no (gets_first x u)).elim,?_,
        fun no => (no (zero_lt_succ l)).elim⟩
      rw [add_zero]
      exact fun _ => fx
    · obtain ⟨y,hy,inside,outside⟩ := read t
      refine ⟨y,nextValue x hy,?_,fun no => outside (fun h => no (succ_lt_succ h))⟩
      intro h
      rw [add_succ,← succ_add]
      exact inside (lt_of_lt_of_le (lt_succ_self t) (lt_succ.mp h))

def bounded (B C L u : M) :=
  lt u B ∧ ∀ j y, Value u j y → le y C ∧ (¬ lt j L → y = num 1)

omit [IsPA M] in
theorem boundedDef (B C L : M) : Definable (bounded B C L) := by
  unfold bounded le Value Gets Drops DropClosed mark bit pair S
  definable

private def target (u i x j y : M) :=
  (j = i → y = x) ∧ (j ≠ i → Value u j y)

omit [IsPA M] in
private theorem targetDef (u i x : M) : Definable₂ (target u i x) := by
  have g := gets_def u
  unfold Definable₂ target Value
  definable

private theorem repack {B C L u i x : M} (hu : bounded B C L u)
    (hi : lt i L) (hx : le x C) :
    ∃ v, lt v (capacity C L) ∧ ∀ j y, Value v j y → target u i x j y := by
  have total (j : M) : ∃ y, le y C ∧ target u i x j y := by
    by_cases e : j = i
    · exact ⟨x,hx,fun _ => rfl,fun no => (no e).elim⟩
    · obtain ⟨y,g⟩ := valueTotal u j
      exact ⟨y,(hu.2 j y g).1,fun h => (e h).elim,fun _ => g⟩
  obtain ⟨v,hv,read⟩ := packSegment _ (targetDef u i x) C total L (num 0)
  refine ⟨v,hv,?_⟩
  intro j y hy
  obtain ⟨z,hz,pass,defaultAt⟩ := read j
  rw [valueUnique hy hz]
  by_cases inRange : lt j L
  · rw [zero_add] at pass
    exact pass inRange
  · have neq : j ≠ i := by
      intro e
      exact inRange (e.symm ▸ hi)
    obtain ⟨a,ha⟩ := valueTotal u j
    have ea := (hu.2 j a ha).2 inRange
    refine ⟨fun e => (neq e).elim,fun _ => ?_⟩
    rw [defaultAt inRange,← ea]
    exact ha

theorem changeAt {B C L u i x : M} (cap : le (capacity C L) B)
    (hu : bounded B C L u) (hi : lt i L) (hx : le x C) :
    ∃ v, bounded B C L v ∧ Update u i x v := by
  obtain ⟨v,hv,atV⟩ := repack hu hi hx
  refine ⟨v,⟨lt_of_lt_of_le hv cap,?_⟩,?_,?_⟩
  · intro j y hy
    have t := atV j y hy
    by_cases e : j = i
    · rw [e,t.1 e]
      exact ⟨hx,fun no => (no hi).elim⟩
    · exact hu.2 j y (t.2 e)
  · obtain ⟨y,hy⟩ := valueTotal v i
    rw [← (atV i y hy).1 rfl]
    exact hy
  · intro j ne y hy
    obtain ⟨z,hz⟩ := valueTotal v j
    rw [valueUnique hy ((atV j z hz).2 ne)]
    exact hz

end Assignments

open Assignments (bounded capacity)

/-- One uniform pool for every index below q and every answer below b.
The initial code may be unpadded and is included unchanged. -/
theorem assignmentClosure (e q b : M) :
    ∃ B : M, ∃ P : M → Prop, Definable P ∧ P e ∧ (∀ u, P u → lt u B) ∧
      ∀ u, P u → ∀ i, lt i q → ∀ x, lt x b → ∃ v, P v ∧ Update u i x v := by
  let L := S (add e q)
  let C := add (add e b) (num 1)
  let B := S (add e (capacity C L))
  have start : bounded B C L e := by
    refine ⟨lt_succ.mpr (le_add_right _ _),?_⟩
    intro j y h
    by_cases g : Gets e j y
    · obtain ⟨t,_,d⟩ := g
      have hj : lt j L := lt_succ.mpr (le_trans (lt_succ.mp d.1) (le_add_right e q))
      have hy : le y e := le_trans (le_of_lt (fst_lt_pair y t)) (lt_succ.mp d.2.1)
      exact ⟨le_trans hy (le_trans (le_add_right _ _) (le_add_right _ _)),
        fun no => (no hj).elim⟩
    · have hy := (h g).2
      rw [hy]
      exact ⟨le_add_left _ _,fun _ => rfl⟩
  refine ⟨B,bounded B C L,Assignments.boundedDef _ _ _,start,fun _ h => h.1,?_⟩
  intro u hu i hi x hx
  have bound : le (capacity C L) B := le_of_lt (lt_succ.mpr (le_add_left _ _))
  have index : lt i L := lt_succ.mpr (le_trans (le_of_lt hi) (le_add_left _ _))
  have digit : le x C := le_trans (le_of_lt hx)
    (le_trans (le_add_left _ _) (le_add_right _ _))
  exact Assignments.changeAt bound hu index digit

#print axioms assignmentClosure
end LTF.LZ
