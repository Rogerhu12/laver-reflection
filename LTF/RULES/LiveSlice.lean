import LTF.RULES.Live

/-! Bounded projection of a mask to the leaves relevant at one
assignment. Both the cutoff and assignment may be nonstandard. -/
namespace LTF.RULES.Stable
open Laver.Arith LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {p s a d c e cut : M}

private theorem boundedCode {P : M → Prop} (dp : Definable P) (b : M)
    (small : ∀ x, P x → lt x b) :
    ∃ t, lt t (pow (num 2) b) ∧ ∀ x, bit t x ↔ P x := by
  obtain ⟨t,ht,bits⟩ := comprehension dp b
  refine ⟨t,ht,?_⟩
  intro x
  constructor
  · intro hit
    by_cases low : lt x b
    · exact (bits x low).mp hit
    obtain ⟨q,_,r,_,eq⟩ := hit
    have high : le (pow (num 2) x) t := by
      rw [eq]
      exact le_trans (le_mul_of_pos_right _ (zero_lt_succ (mul (num 2) q)))
        (le_add_right (pair x q) r)
    exact (not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt low)) high) ht).elim
  · intro hit
    exact (bits x (small x hit)).mpr hit

def sliceLimit (cut e : M) := pow (num 2) (pair cut (S e))
def Slice (p cut e t : M) :=
  ∀ c v, mark t c v ↔ v = e ∧ lt c cut ∧ mark p c e

theorem slice (p cut e : M) : ∃ t, lt t (sliceLimit cut e) ∧ Slice p cut e t := by
  let P := fun z : M => ∃ c, z = pair c e ∧ lt c cut ∧ mark p c e
  have dp : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨t,small,spec⟩ := boundedCode dp (pair cut (S e)) (by
    rintro z ⟨c,rfl,low,_⟩
    exact pair_lt_pair low (lt_succ_self e))
  refine ⟨t,small,?_⟩
  intro c v
  change bit t (pair c v) ↔ _
  rw [spec]
  constructor
  · rintro ⟨j,eq,low,hit⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨rfl,low,hit⟩
  · rintro ⟨rfl,low,hit⟩
    exact ⟨c,rfl,low,hit⟩

theorem slicesInclude (hp : Slice p cut e a) (hs : Slice s cut e d) :
    Free.Includes a d p s := by
  constructor
  · intro c v hit
    obtain ⟨rfl,_,old⟩ := (hp c v).mp hit
    exact old
  · intro c v hit
    obtain ⟨rfl,_,old⟩ := (hs c v).mp hit
    exact old

theorem sliceForces {P : Prop}
    (hp : Slice p (S c) e a) (hs : Slice s (S c) e d)
    (forced : Free.Forces p s c e P) : Free.Forces a d c e P := by
  intro t compatible
  apply forced t
  refine ⟨compatible.1,?_⟩
  intro q low
  exact ⟨fun hit => (compatible.2 q low).1 ((hp q e).mpr ⟨rfl,low,hit⟩),
    fun hit => (compatible.2 q low).2 ((hs q e).mpr ⟨rfl,low,hit⟩)⟩

#print axioms slice
#print axioms sliceForces
end LTF.RULES.Stable
