import LTF.TOP3.SyntaxTally

/-! Strict increase of the count when a new bounded index is seen.
No enumeration of the externally infinite interval is used. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {P Q : M → Prop} {n x y i u v : M}

namespace Tick
variable {p q : Prop}

theorem compare (a : Tick p x u) (b : Tick q y v)
    (sub : p → q) (w : le x y) : le u v := by
  rcases a with ⟨l,rfl⟩|⟨_,rfl⟩ <;> rcases b with ⟨_,rfl⟩|⟨k,rfl⟩
  · exact Wire.succMono w
  · exact (k (sub l)).elim
  · exact le_trans w (le_of_lt (lt_succ_self _))
  exact w

theorem strict (a : Tick p x u) (b : Tick q y v)
    (sub : p → q) (w : lt x y) : lt u v := by
  rcases a with ⟨l,rfl⟩|⟨_,rfl⟩ <;> rcases b with ⟨_,rfl⟩|⟨k,rfl⟩
  · exact succ_lt_succ w
  · exact (k (sub l)).elim
  · exact lt_trans w (lt_succ_self _)
  exact w

theorem gain (a : Tick p x u) (b : Tick q y v)
    (l : ¬p) (r : q) (w : le x y) : lt u v := by
  rw [(a.resolve_left (fun h => l h.1)).2,(b.resolve_right (fun h => h.1 r)).2]
  exact lt_succ.mpr w

end Tick

namespace Tally

def Compare (P Q : M → Prop) (n : M) :=
  ∀ x y, Tally P n x → Tally Q n y →
    le x y ∧ ∀ i, lt i n → ¬P i → Q i → lt x y

omit [IsPA M] in
private theorem test (p : Definable P) (q : Definable Q) :
    Definable (Compare P Q) := by
  have a := graphDef p
  have b := graphDef q
  unfold Definable Compare le
  repeat' first
    | apply app₂ a
    | apply app₂ b
    | apply app₁ p
    | apply app₁ q
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var

theorem compare (p : Definable P) (q : Definable Q) (sub : ∀ i, P i → Q i)
    (n : M) : Compare P Q n := by
  apply induction_on n (test p q)
  · intro x y a b
    exact ⟨le_trans a.1 (zero_le _),fun i h => (not_lt_zero i h).elim⟩
  intro k prior u v a b
  obtain ⟨x,f,t⟩ := a.retreat
  obtain ⟨y,g,z⟩ := b.retreat
  obtain ⟨m,h⟩ := prior x y f g
  refine ⟨t.compare z (sub k) m,?_⟩
  intro i l u v
  rcases lt_succ.mp l with w|rfl
  · exact t.strict z (sub k) (h i w u v)
  exact t.gain z u v m

theorem unique (p : Definable P) (a : Tally P n x) (b : Tally P n y) : x = y := by
  have e := compare p p (fun _ g => g) n
  exact le_antisymm (e _ _ a b).1 (e _ _ b a).1

#print axioms compare
#print axioms unique
end Tally
end LTF.TOP3.Command.Syntax
