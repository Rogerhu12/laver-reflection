import LTF.I.HornUnpack
import LTF.I.InternalReading

/-! Exact inversions of rows 6 and 5. The matrix code, output and
depth are retained, even when the prefix length is nonstandard. -/
namespace LTF.I.Translate.PAInd
open A.Model B.Internal
variable {M : Type} [Ops M] [IsPA M]

private def Heads (h l : M) : Prop :=
  (∀ t c p, h = result (pair t c) p → l = blockRow t c (num 0) p) ∧
  (∀ c d p, h = blockRow (num 0) c d p → l = matrixRow c d p) ∧
  (∀ k c d p, h = blockRow (S k) c d p →
    ∃ q, l = blockRow k c (S d) q ∧ p = Internal.wrap d q)

private theorem different {i j : Nat} (hne : i ≠ j) {x y : M}
    (e : pair (num i) x = pair (num j) y) : False :=
  sound (A.Outer.neNum hne) (M := M) Fin.elim0 (pair_inj e).1

private theorem low {i : Nat} (hi : i < 5) (x y : M) : Heads (pair (num i) x) y := by
  refine ⟨fun _ _ _ h => ?_,fun _ _ _ h => ?_,fun _ _ _ _ h => ?_⟩
  · exact (different (i := i) (j := 6) (by omega) h).elim
  · exact (different (i := i) (j := 5) (by omega) h).elim
  · exact (different (i := i) (j := 5) (by omega) h).elim

private theorem fields {k c d p l x y q : M} (h : blockRow k c d p = blockRow l x y q) :
    k = l ∧ c = x ∧ d = y ∧ p = q := by
  have e := pair_inj (pair_inj h).2
  have f := pair_inj e.2
  have g := pair_inj f.2
  exact ⟨e.1,f.1,g.1,(pair_inj g.2).1⟩

private theorem startHeads (t c p : M) :
    Heads (result (pair t c) p) (blockRow t c (num 0) p) := by
  refine ⟨?_,fun _ _ _ h => ?_,fun _ _ _ _ h => ?_⟩
  · intro i x q h
    have e := pair_inj (pair_inj h).2
    obtain ⟨rfl,rfl⟩ := pair_inj e.1
    rw [(pair_inj e.2).1]
  · exact (different (i := 6) (j := 5) (by decide) h).elim
  · exact (different (i := 6) (j := 5) (by decide) h).elim

private theorem zeroHeads (c d p : M) :
    Heads (blockRow (num 0) c d p) (matrixRow c d p) := by
  refine ⟨fun _ _ _ h => ?_,?_,fun k _ _ _ h => ?_⟩
  · exact (different (i := 5) (j := 6) (by decide) h).elim
  · intro x y q h
    obtain ⟨_,rfl,rfl,rfl⟩ := fields h
    rfl
  · exact (succ_ne_zero k (fields h).1.symm).elim

private theorem nextHeads (k c d q : M) :
    Heads (blockRow (S k) c d (Internal.wrap d q)) (blockRow k c (S d) q) := by
  refine ⟨fun _ _ _ h => ?_,fun _ _ _ h => ?_,?_⟩
  · exact (different (i := 5) (j := 6) (by decide) h).elim
  · exact (succ_ne_zero k (fields h).1).elim
  · intro j x y p h
    obtain ⟨e,rfl,rfl,rfl⟩ := fields h
    rw [succ_inj e]
    exact ⟨q,rfl,rfl⟩

private theorem heads (c : Clause) (hc : c ∈ program) (γ : Fin c.arity → M) :
    Heads (val γ c.head) (val γ c.lhs) := by
  rcases List.mem_append.mp hc with ht|hf
  · simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact low (i := 3) (by decide) _ _
  · simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · exact low (i := 4) (by decide) _ _
    · change Fin 10 → M at γ
      exact zeroHeads (γ 0) (γ 2) (γ 3)
    · change Fin 10 → M at γ
      exact nextHeads (γ 5) (γ 0) (γ 2) (γ 3)
    · change Fin 10 → M at γ
      exact startHeads (γ 5) (γ 0) (γ 3)

theorem answerBlock {t c p : M} (h : Derived program (result (pair t c) p)) :
    Derived program (blockRow t c (num 0) p) := by
  obtain ⟨u,hu,γ,e,l,_⟩ := unpack (x := result (pair t c) p) (B.HeadCheck.nonzero _ _) h
  rw [← (heads u hu γ).1 t c p e]
  exact l

theorem blockMatrix {c d p : M} (h : Derived program (blockRow (num 0) c d p)) :
    Derived program (matrixRow c d p) := by
  obtain ⟨u,hu,γ,e,l,_⟩ := unpack (x := blockRow (num 0) c d p) (B.HeadCheck.nonzero _ _) h
  rw [← (heads u hu γ).2.1 c d p e]
  exact l

theorem blockChild {k c d p : M} (h : Derived program (blockRow (S k) c d p)) :
    ∃ q, Derived program (blockRow k c (S d) q) ∧ p = Internal.wrap d q := by
  obtain ⟨u,hu,γ,e,l,_⟩ := unpack (x := blockRow (S k) c d p) (B.HeadCheck.nonzero _ _) h
  obtain ⟨q,he,hp⟩ := (heads u hu γ).2.2 k c d p e
  rw [he] at l
  exact ⟨q,l,hp⟩

end LTF.I.Translate.PAInd
