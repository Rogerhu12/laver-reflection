import LTF.H6.Atomic
import LTF.H6.Rank
import LTF.G.Rows

/-!
# The internal language at one width

Decode the complete `generated` and `language` formulas for an arbitrary
ambient relation. The variables are objects of this relation. Only the
five fixed constructor tags use external natural numbers.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
open LTF.H6.Atomic (Tagged Node holds_tag holds_node)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

/-- Closure under both kinds of atom, negation, implication and rebinding. -/
def Generated (r : α → α → Prop) (n F : α) :=
  H6.Atomic.Generated r n F ∧
  (∀ a p, r a F ∧ Tagged r 2 p a → r p F) ∧
  (∀ a b p, r a F ∧ r b F ∧ Node r 3 p a b → r p F) ∧
  (∀ i a p, r i n ∧ r a F ∧ Node r 4 p i a → r p F)

/-- Leastness quantifies over all objects of the ambient interpretation. -/
def Language (r : α → α → Prop) (n F : α) :=
  Generated r n F ∧ ∀ G, Generated r n G → ∀ p, r p F → r p G

theorem holds_generated (n F : Fin m) :
    Holds r θ (generated n F).body ↔ Generated r (θ n) (θ F) := by
  let x := u₂ (fresh m)
  let y := u (fresh (m+1))
  let z := fresh (m+2)
  simp only [generated,holds_conj,Generated]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · change Holds r θ (univ (univ (univ (arr
      (conj (mem x (u₃ n)) (conj (mem y (u₃ n)) (disj (binary 0 z x y) (binary 1 z x y))))
      (mem z (u₃ F)))))).body ↔ _
    simp only [holds_univ,holds_arr,holds_conj,holds_mem,holds_disj,holds_node,
      x,y,z,u₃,u₂,read_old,read_new,H6.Atomic.Generated]
  · change Holds r θ (univ (univ (arr
      (conj (mem (u (fresh m)) (u₂ F)) (tag 2 (fresh (m+1)) (u (fresh m))))
      (mem (fresh (m+1)) (u₂ F))))).body ↔ _
    simp only [holds_univ,holds_arr,holds_conj,holds_mem,holds_tag,u₂,read_old,read_new]
  · change Holds r θ (univ (univ (univ (arr
      (conj (mem x (u₃ F)) (conj (mem y (u₃ F)) (binary 3 z x y)))
      (mem z (u₃ F)))))).body ↔ _
    simp only [holds_univ,holds_arr,holds_conj,holds_mem,holds_node,
      x,y,z,u₃,u₂,read_old,read_new]
  · change Holds r θ (univ (univ (univ (arr
      (conj (mem x (u₃ n)) (conj (mem y (u₃ F)) (binary 4 z x y)))
      (mem z (u₃ F)))))).body ↔ _
    simp only [holds_univ,holds_arr,holds_conj,holds_mem,holds_node,
      x,y,z,u₃,u₂,read_old,read_new]

theorem holds_language (n F : Fin m) :
    Holds r θ (language n F).body ↔ Language r (θ n) (θ F) := by
  change Holds r θ (conj (generated n F) (univ
    (arr (generated (u n) (fresh m)) (subset (u F) (fresh m))))).body ↔ _
  simp only [holds_conj,holds_generated,holds_univ,holds_arr,H6.Rank.subsetAt,
    H6.Rank.SubsetOf,read_old,read_new,Language]

/-- Every member of a finite tag has a strictly smaller index.
The relation need not be extensional or well founded. -/
theorem numeral_member {k : Nat} {t x : α} (h : B.IsNum r k t) (e : r x t) :
    ∃ j, j < k ∧ B.IsNum r j x := by
  induction k generalizing t with
  | zero => exact (h x e).elim
  | succ k ih =>
    obtain ⟨y,hy,step⟩ := h
    rcases (step x).mp e with prev | eq
    · obtain ⟨j,hj,d⟩ := ih hy prev
      exact ⟨j,Nat.lt_succ_of_lt hj,d⟩
    · exact ⟨k,Nat.lt_succ_self _,eq.symm ▸ hy⟩

private theorem numeral_le {k l : Nat} {t : α} (h : B.IsNum r k t) (g : B.IsNum r l t) :
    k ≤ l := by
  induction k generalizing t l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨x,hx,step⟩ := h
    obtain ⟨j,hj,d⟩ := numeral_member g ((step x).mpr (.inr rfl))
    exact Nat.lt_of_le_of_lt (ih hx d) hj

theorem tagged_inj {k l : Nat} {p a b : α}
    (h : Tagged r k p a) (g : Tagged r l p b) : k = l ∧ a = b := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨u,hu,f⟩ := g
  obtain ⟨eq,ab⟩ := G.op_unique (r := r) (p := p) (x := t) (y := a) (a := u) (b := b) e f
  subst u
  exact ⟨Nat.le_antisymm (numeral_le ht hu) (numeral_le hu ht),ab⟩

theorem node_inj {k l : Nat} {p a b c d : α}
    (h : Node r k p a b) (g : Node r l p c d) : k = l ∧ a = c ∧ b = d := by
  obtain ⟨x,e,hx⟩ := h
  obtain ⟨y,f,hy⟩ := g
  obtain ⟨kl,xy⟩ := tagged_inj hx hy
  subst y
  exact ⟨kl,G.op_unique (r := r) (p := x) (x := a) (y := b) (a := c) (b := d) e f⟩

/-- Width zero has no atoms, so any empty object realizes the language. -/
theorem language_empty {n F : α} (hn : ∀ i, ¬ r i n) (hf : ∀ p, ¬ r p F) :
    Language r n F := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ _ p h => (hf p h).elim⟩
  · exact fun i _ _ h => (hn i h.1).elim
  · exact fun a _ h => (hf a h.1).elim
  · exact fun a _ _ h => (hf a h.1).elim
  · exact fun i _ _ h => (hn i h.1).elim

#print axioms holds_language
#print axioms node_inj
end LTF.TOP2
