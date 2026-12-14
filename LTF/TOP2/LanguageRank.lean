import LTF.TOP2.LanguageRows
import LTF.G.Ranks

/-!
# A syntax bound from the original rank recursion

Use the actual union-of-powersets rule at a limit level. Two elements
occur together at an earlier stage, so every existing doubleton and
Kuratowski pair of elements belongs to the level. The same argument
covers every successor in the internal definition of a natural.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds setAt)
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.Rank (Rule Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

theorem holds_transitive (a : Fin m) :
    Holds r θ (transitive a).body ↔ G.Closed r (θ a) := by
  change Holds r θ (univ (arr (mem (fresh m) (u a)) (subset (fresh m) (u a)))).body ↔ _
  simp only [holds_univ,holds_arr,holds_mem,H6.Rank.subsetAt,SubsetOf,
    read_old,read_new,G.Closed]

theorem holds_ordinal (a : Fin m) :
    Holds r θ (ordinal a).body ↔ G.Ordinal r (θ a) := by
  let x := u (fresh m)
  let y := fresh (m+1)
  change Holds r θ (conj (transitive a)
    (conj (univ (arr (mem (fresh m) (u a)) (transitive (fresh m))))
      (univ (univ (arr (conj (mem x (u₂ a)) (mem y (u₂ a)))
        (disj (atMost x y) (mem y x))))))).body ↔ _
  simp only [holds_conj,holds_transitive,holds_univ,holds_arr,holds_mem,holds_disj,
    holds_atMost,AtMost,x,y,u₂,read_old,read_new,G.Ordinal]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro cmp i j hi hj
    rcases cmp i j ⟨hi,hj⟩ with (ij | e) | ji
    · exact .inr (.inl ij)
    · exact .inl e
    · exact .inr (.inr ji)
  · rintro cmp i j ⟨hi,hj⟩
    rcases cmp i j hi hj with e | ij | ji
    · exact .inl (.inr e)
    · exact .inl (.inl ij)
    · exact .inr ji

theorem holds_limit (a : Fin m) :
    Holds r θ (limit a).body ↔ G.Limit r (θ a) := by
  let i := fresh m
  let j := fresh (m+1)
  change Holds r θ (conj (ordinal a) (conj (neg (numeral 0 a))
    (univ (arr (mem i (u a))
      (existsF (conj (mem j (u₂ a)) (mem (u i) j))))))).body ↔ _
  have zero : Holds r θ (neg (numeral 0 a)).body ↔ ¬ Holds r θ (numeral 0 a).body :=
    Iff.rfl
  simp only [holds_conj,holds_ordinal,zero,holds_numeral,B.IsNum,holds_univ,
    holds_arr,holds_mem,holds_ex,i,j,u₂,read_old,read_new,G.Limit,G.EmptyAt]

/-- A transitive level with nonempty index, and earlier transitive
stages covering each pair of elements together with all their subsets. -/
structure RankBound (r : α → α → Prop) (V : α) : Prop where
  closed : G.Closed r V
  empty : ∀ z, (∀ u, ¬ r u z) → r z V
  common : ∀ x y, r x V → r y V → ∃ A, r A V ∧ G.Closed r A ∧
    r x A ∧ r y A ∧ ∀ z, SubsetOf r z A → r z V

variable {l V n H : α}

private theorem stageClosed
    (rules : ∀ i A, Entry r H i A → Rule r H i A)
    (last : Entry r H l V) (tr : G.Closed r l) : G.Closed r V := by
  intro x hx y hy
  obtain ⟨i,A,hi,ea,s⟩ := (rules l V last x).mp hx
  obtain ⟨j,B,hj,eb,t⟩ := (rules i A ea y).mp (s y hy)
  exact (rules l V last y).mpr ⟨j,B,tr i hi j hj,eb,t⟩

private theorem aboveBoth (lim : G.Limit r l) {i j : α} (hi : r i l) (hj : r j l) :
    ∃ k, r k l ∧ r i k ∧ r j k := by
  rcases lim.1.2.2 i j hi hj with e | ij | ji
  · obtain ⟨k,hk,jk⟩ := lim.2.2 j hj
    exact ⟨k,hk,e.symm ▸ jk,jk⟩
  · obtain ⟨k,hk,jk⟩ := lim.2.2 j hj
    exact ⟨k,hk,lim.1.2.1 k hk j jk i ij,jk⟩
  · obtain ⟨k,hk,ik⟩ := lim.2.2 i hi
    exact ⟨k,hk,ik,lim.1.2.1 k hk i ik j ji⟩

theorem rankBound (lim : G.Limit r l) (stage : Stage r l V) : RankBound r V := by
  obtain ⟨D,H,succ,graph,last,rules⟩ := stage
  have get (i : α) (hi : r i l) : ∃ A, Entry r H i A := by
    obtain ⟨A,ea,_⟩ := graph.2 i ((succ i).mpr (.inl hi))
    exact ⟨A,ea⟩
  have endRule := rules l V last
  refine ⟨stageClosed rules last lim.1.1,?_,?_⟩
  · intro z hz
    apply Classical.byContradiction
    intro miss
    apply lim.2.1
    intro i hi
    obtain ⟨A,ea⟩ := get i hi
    exact miss ((endRule z).mpr ⟨i,A,hi,ea,fun u h => (hz u h).elim⟩)
  · intro x y hx hy
    obtain ⟨i,A,hi,ea,s⟩ := (endRule x).mp hx
    obtain ⟨j,B,hj,eb,t⟩ := (endRule y).mp hy
    obtain ⟨k,hk,ik,jk⟩ := aboveBoth lim hi hj
    obtain ⟨C,ec⟩ := get k hk
    have put : ∀ z, SubsetOf r z C → r z V :=
      fun z u => (endRule z).mpr ⟨k,C,hk,ec,u⟩
    exact ⟨C,put C (fun _ h => h),stageClosed rules ec (lim.1.2.1 k hk),
      (rules k C ec x).mpr ⟨i,A,ik,ea,s⟩,(rules k C ec y).mpr ⟨j,B,jk,eb,t⟩,put⟩

/-- Apply the internal natural-number test to any inductive object.
In particular D may be a separation inside a limit level. -/
theorem naturalMember {D : α} (hn : InOmega r n)
    (empty : ∀ z, B.IsNum r 0 z → r z D)
    (step : ∀ z, r z D → ∀ v, B.IsSucc r z v → r v D) : r n D := by
  let f := fun (s z : α) => setAt (setAt (fun _ => n) 3 s) 4 z
  change (∀ s : α,
    (∀ z : α, Holds r (f s z) (B.emptyAt 4) → r z s) →
    (∀ z : α, r z s → ∀ v : α, Holds r (setAt (f s z) 5 v) (B.succAt 4 5) → r v s) →
    r n s) at hn
  apply hn D
  · exact fun z hz => empty z ((B.holds_emptyAt (r := r) (s := f D z) 4).mp hz)
  · exact fun z hz v hv => step z hz v
      ((B.holds_succAt (r := r) (s := setAt (f D z) 5 v) 4 5).mp hv)

namespace RankBound
variable (h : RankBound r V)
include h

theorem successor (x : α) (hx : r x V) (v : α) (step : B.IsSucc r x v) : r v V := by
  obtain ⟨A,_,tr,xa,_,put⟩ := h.common x x hx hx
  apply put
  intro u hu
  rcases (step u).mp hu with ux | e
  · exact tr x xa u ux
  · exact e.symm ▸ xa

/-- Apply the natural-number test to V itself. There is no restriction
to numerals obtainable by an external finite recursion. -/
theorem natural (hn : InOmega r n) : r n V :=
  naturalMember hn h.empty h.successor

theorem numeral {k : Nat} {z : α} (hz : B.IsNum r k z) : r z V := by
  induction k generalizing z with
  | zero => exact h.empty z hz
  | succ k ih =>
    obtain ⟨x,hx,s⟩ := hz
    exact h.successor x (ih hx) z s

theorem doubleton {x y p : α} (hx : r x V) (hy : r y V) (hp : Doubleton r p x y) :
    r p V := by
  obtain ⟨A,_,_,xa,ya,put⟩ := h.common x y hx hy
  apply put
  intro z hz
  rcases (hp z).mp hz with e | e
  · exact e.symm ▸ xa
  · exact e.symm ▸ ya

theorem pair {x y p : α} (hx : r x V) (hy : r y V) (hp : Pair r p x y) : r p V := by
  obtain ⟨a,b,ha,hb,hp⟩ := hp
  exact h.doubleton (h.doubleton hx hx ha) (h.doubleton hx hy hb) hp

theorem tagged {k : Nat} {p a : α} (ha : r a V) (hp : Tagged r k p a) : r p V := by
  obtain ⟨t,ht,pair⟩ := hp
  exact h.pair (h.numeral ht) ha pair

theorem node {k : Nat} {p a b : α} (ha : r a V) (hb : r b V) (hp : Node r k p a b) :
    r p V := by
  obtain ⟨d,pair,tag⟩ := hp
  exact h.tagged (h.pair ha hb pair) tag

theorem generated (hn : InOmega r n) : Generated r n V := by
  have name := h.closed n (h.natural hn)
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j p ⟨hi,hj,hp | hp⟩
    · exact h.node (name i hi) (name j hj) hp
    · exact h.node (name i hi) (name j hj) hp
  · exact fun _ _ e => h.tagged e.1 e.2
  · exact fun _ _ _ e => h.node e.1 e.2.1 e.2.2
  · exact fun i _ _ e => h.node (name i e.1) e.2.1 e.2.2

end RankBound

/-- Construct the least language at this very width using the source
level as bound. The only row requested is one explicit separation. -/
theorem languageOfStage (lim : G.Limit r l) (stage : Stage r l V) (hn : InOmega r n)
    (cut : G.Row r (fun p => r p V ∧ ∀ G, Generated r n G → r p G)) :
    ∃ F, Language r n F :=
  languageOfRow ((rankBound lim stage).generated hn) cut

#print axioms holds_limit
#print axioms rankBound
#print axioms languageOfStage
end LTF.TOP2
