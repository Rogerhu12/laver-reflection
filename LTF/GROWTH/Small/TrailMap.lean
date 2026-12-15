import LTF.GROWTH.Small.Trail
import LTF.GROWTH.Small.Expressions

/-! Definable images and internal monotonicity for paths. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
variable {R Q : M → M → Prop} {F G : M → M}

omit [IsPA M] in
theorem mapRel {N : Nat} {f g : (Fin N → M) → M}
    (D : Definable₂ R) (a : Map f) (b : Map g) :
    DP (fun e => R (f e) (g e)) :=
  Map.use (F := R) (fun i j => app₂ D (dt_var i) (dt_var j)) a b

omit [IsPA M] in
theorem graphComp (f : Definable₂ (fun i x => F i = x))
    (g : Definable₂ (fun i x => G i = x)) :
    Definable₂ (fun i x => G (F i) = x) :=
  mapRel (R := fun i x => G i = x) g (mapOne f (mapVar 0)) (mapVar 1)

theorem Trail.shift (h : Trail R n x y) (f : Definable₂ (fun i x => F i = x))
    (d : Definable₂ Q) (step : ∀ u v, R u v → Q (F u) (F v)) :
    Trail Q n (F x) (F y) := by
  obtain ⟨G,g,a,b,e⟩ := h.stream
  have t := Trail.trace (n := n) d (graphComp g f) (fun i l => step _ _ (e i l))
  rwa [a,b] at t

theorem climb (f : Definable₂ (fun i x => F i = x)) (p : le i j) (q : le j n)
    (h : ∀ x, lt x n → le (F x) (F (S x))) : le (F i) (F j) := by
  let A := fun r => le i r → le (F i) (F r)
  have df : Definable A := by unfold A; small_def
  refine reach (n := n) df ?_ ?_ q p
  · intro t
    rw [le_antisymm t (zero_le _)]
    exact le_refl _
  intro r rn ih b
  rcases b with u|u
  · exact le_trans (ih (lt_succ.mp u)) (h _ rn)
  rw [u]
  exact le_refl _

theorem growing (f : Definable₂ (fun i x => F i = x)) (p : lt i j) (q : le j n)
    (h : ∀ x, lt x n → lt (F x) (F (S x))) : lt (F i) (F j) :=
  lt_of_lt_of_le (h i (lt_of_lt_of_le p q))
    (climb f (succ_le_of_lt p) q (fun _ y => le_of_lt (h _ y)))

theorem twoBelow (p : lt (num 1) x) : le (num 2) x := by
  rw [numeral 1]
  exact succ_le_of_lt p

theorem Trail.trim (h : Trail R n x y) (d : Definable₂ R) (p : le m n) :
    ∃ z, Trail R m x z ∧ ∃ r, Trail R r z y := by
  obtain ⟨r,f⟩ := difference p
  rw [f] at h
  obtain ⟨z,a,b⟩ := h.split d
  exact ⟨z,a,r,b⟩

#print axioms Trail.shift
#print axioms growing
end LTF.GROWTH.Small
