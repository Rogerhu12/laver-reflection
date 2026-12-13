import Std

/-! List calculations for an arbitrary arithmetic domain. The only
induction hypotheses are the induction *rules* for two displayed
first-order predicates. No externally finite enumeration is used. -/
namespace LTF.F

structure Spine (M : Type) where
  z : M
  s : M → M
  lt : M → M → Prop
  add : M → M → M
  pair : M → M → M
  drop : M → M → M → Prop
  get : M → M → M → Prop
  plusZero : ∀ i, add i z = i
  zeroPlus : ∀ i, add z i = i
  plusSucc : ∀ i k, add i (s k) = add (s i) k
  noZero : ∀ j, ¬lt j z
  split : ∀ {j i}, lt j (s i) → lt j i ∨ j = i
  root : ∀ {a x}, drop a z x → x = a
  previous : ∀ {a i y}, drop a (s i) y → ∃ x, drop a i (pair x y) ∧ get a i x
  unique : ∀ {a i x y}, get a i x → get a i y → x = y

namespace Spine
variable {M : Type} (L : Spine M)

def Inducts (P : M → Prop) :=
  P L.z → (∀ j, P j → P (L.s j)) → ∀ j, P j

def positions (a t : M) :=
  ∀ u, L.drop a t u → ∀ j, L.lt j t → ∃ v, L.get a j v

def back (a c l k : M) :=
  ∀ i, L.add i k = l → ∃ u, L.drop a i u ∧ L.drop c i u

/-- A recognized drop suffices to supply every earlier list read,
without any assumption that the list has a standard length. -/
theorem positionsOfDrop {a : M} (ind : L.Inducts (L.positions a)) :
    ∀ t, L.positions a t := by
  refine ind ?_ ?_
  · intro _ _ j hj
    exact (L.noZero j hj).elim
  · intro i ih u hu j hj
    obtain ⟨x, hx, gx⟩ := L.previous hu
    rcases L.split hj with h | rfl
    · exact ih _ hx _ h
    · exact ⟨x,gx⟩

/-- Work back from a common terminator. Only the entries of the
first list need to be matched against entries of the second list. -/
theorem ext {a c l : M} (ind : L.Inducts (L.back a c l))
    (ha : L.drop a l L.z) (hc : L.drop c l L.z)
    (matchAt : ∀ j x, L.get a j x → L.get c j x) : c = a := by
  have allBack : ∀ k, L.back a c l k := by
    refine ind ?_ ?_
    · intro i h
      rw [L.plusZero] at h
      rw [h]
      exact ⟨L.z,ha,hc⟩
    · intro k ih i h
      rw [L.plusSucc] at h
      obtain ⟨u,hu,hv⟩ := ih _ h
      obtain ⟨x,hx,gx⟩ := L.previous hu
      obtain ⟨y,hy,gy⟩ := L.previous hv
      have e := L.unique (matchAt i x gx) gy
      subst y
      exact ⟨L.pair x u,hx,hy⟩
  obtain ⟨_,hu,hv⟩ := allBack l L.z (L.zeroPlus l)
  exact (L.root hv).symm.trans (L.root hu)

/-- The independently read terminal value of each parameter history
is what appears in the suffix. The correctness proof consumes exactly
those histories, with no uniform bound on their lengths. -/
theorem suffix {a c l t w : M} (ind : L.Inducts (L.back a c l))
    (ha : L.drop a l L.z) (hc : L.drop c l L.z) (hw : L.drop w t c)
    (path : M → M → Prop)
    (ends : ∀ j x, L.get a j x →
      ∃ v h, L.get c j v ∧ path h x ∧ L.get h x v)
    (correct : ∀ j x, L.get a j x → ∀ h, path h x → L.get h x x) :
    L.drop w t a := by
  have e : c = a := by
    apply L.ext ind ha hc
    intro j x hj
    obtain ⟨v,h,hv,p,f⟩ := ends j x hj
    have eq := L.unique f (correct j x hj h p)
    subst v
    exact hv
  rw [← e]
  exact hw

/-- Bound the prefix entries only. The cutoff U and the level s are
fixed *outside* the index. No bound on the packed list is used. -/
theorem prefixBound {w t c U level : M} (ind : L.Inducts (L.positions w))
    (hw : L.drop w t c)
    (eligible : ∀ j v, L.lt j t → L.get w j v → L.lt v U)
    (initial : ∀ v, L.lt v U → L.lt v level) :
    ∀ j, L.lt j t → ∃ v, L.lt v level ∧ L.get w j v := by
  intro j hj
  obtain ⟨v,hv⟩ := L.positionsOfDrop ind t _ hw j hj
  exact ⟨v, initial v (eligible j v hj hv), hv⟩

#check suffix
#print axioms ext
#print axioms suffix
#print axioms prefixBound
end Spine
end LTF.F
