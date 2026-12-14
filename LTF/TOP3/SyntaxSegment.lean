import LTF.TOP3.SyntaxWidth
import LTF.TOP3.WireRoom

/-! A single arithmetic bound obtained from the code of the given
proof applies to every checked segment, including a shortened segment
used by a mixed MP. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
open LTF.TOP3.Wire (segmentLe amountRoom)
variable {M : Type} [Ops M] [IsPA M] {d t q m : M}

theorem rowPrice (q r p : M) :
    le (pow (num 2) (pow (num 2) q)) (row q r p) := by
  have h : le (pow (num 2) (pow (num 2) q)) (Wire.amount q r p) :=
    le_trans (pow_le_pow_two (powPair q (pair r (num 0))))
      (le_mul_of_pos_right _ (zero_lt_succ _))
  exact le_trans h (le_trans (le_add_right _ _) (amountRoom ..))

theorem checkedPrice (ok : Checked t q) : le (pow (num 2) (pow (num 2) q)) t := by
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases h with
  | logic z _ _ _ _ | zf z _ _ | scheme z _ _ =>
    rw [← (Leaf.shorten ok rfl).1]
    exact rowPrice ..
  | mp z p i j a =>
    have e := (decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ ok rfl).1
    rw [e]
    exact rowPrice ..
  | gen z _ _ _ _ =>
    rw [(generalization ok rfl).1]
    exact rowPrice ..

theorem segmentPrice (hit : Segment d t) (ok : Checked t q) :
    le (pow (num 2) (pow (num 2) q)) d :=
  le_trans (checkedPrice ok) (segmentLe hit)

theorem segmentCode (hi : lt d (tower (S (S (S m)))))
    (hit : Segment d t) (ok : Checked t q) :
    lt q (tower (S m)) ∧ le (S (S (depth q))) (width m) := by
  have e := below (a := q) (le_refl _) (below (segmentPrice hit ok) hi)
  exact ⟨e,size e⟩

theorem sameBound (ok : Checked d q) :
    ∃ m, le (tower (S (S m))) d ∧ lt d (tower (S (S (S m)))) ∧
      ∀ t u, Segment d t → Checked t u →
        lt u (tower (S m)) ∧ le (S (S (depth u))) (width m) := by
  have bottom : le (tower (S (S (num 0)))) d := by
    rw [rise,rise,start]
    exact le_trans (pow_le_pow_two (pow_le_pow_two (zero_le q))) (checkedPrice ok)
  obtain ⟨j,low,high⟩ := cut d
  rcases zero_or_succ j with rfl|⟨i,rfl⟩
  · have s : lt (tower (S (num 0 : M))) (tower (S (S (num 0)))) := by
      rw [rise (S (num 0 : M))]
      exact lt_two_pow_self _
    exact (not_lt_of_le (le_trans (le_of_lt s) bottom) high).elim
  rcases zero_or_succ i with rfl|⟨n,rfl⟩
  · exact (not_lt_of_le bottom high).elim
  exact ⟨n,low,high,fun _ _ hit proof => segmentCode high hit proof⟩

#print axioms segmentPrice
#print axioms sameBound
end LTF.TOP3.Command.Syntax
