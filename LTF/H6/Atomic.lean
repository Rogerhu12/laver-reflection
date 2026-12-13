import LTF.H6.Maps

/-!
# Atomic information in the exact agreement formula

Only the two atomic clauses of each full truth table are needed.
This extraction uses the unmodified formula, including the existential
quantifier for a transported assignment.
-/
namespace LTF.H6.Atomic
open LTF.B.Fm (Holds)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.H6.FiniteGraph (Maps holds_maps)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

def Tagged (r : α → α → Prop) (k : Nat) (p d : α) :=
  ∃ t, B.IsNum r k t ∧ Pair r p t d

def Node (r : α → α → Prop) (k : Nat) (p i j : α) :=
  ∃ d, Pair r d i j ∧ Tagged r k p d

def Generated (r : α → α → Prop) (n F : α) :=
  ∀ i j p, r i n ∧ r j n ∧ (Node r 0 p i j ∨ Node r 1 p i j) → r p F

def Rule (r : α → α → Prop) (k : Nat) (P : α → α → Prop) (n S s : α) :=
  ∀ i j p, r i n ∧ r j n ∧ Node r k p i j →
    (Entry r S p s ↔ ∃ x y, Entry r s i x ∧ Entry r s j y ∧ P x y)

def Table (r : α → α → Prop) (n V S : α) :=
  ∀ s, Maps r s n V → Rule r 0 Eq n S s ∧ Rule r 1 r n S s

def Transport (r : α → α → Prop) (e n s t : α) :=
  ∀ i, r i n → ∃ x y, Entry r s i x ∧ Entry r t i y ∧ Entry r e x y

def Agree (r : α → α → Prop) (e n V W F S T : α) :=
  ∀ s, Maps r s n V → ∃ t, Maps r t n W ∧ Transport r e n s t ∧
    ∀ p, r p F → (Entry r S p s ↔ Entry r T p t)

theorem holds_tag (k : Nat) (p d : Fin m) :
    Holds r θ (tag k p d).body ↔ Tagged r k (θ p) (θ d) := by
  change Holds r θ (existsF (conj (numeral k (fresh m))
    (orderedPair (u p) (fresh m) (u d)))).body ↔ _
  simp only [holds_ex,holds_conj,holds_numeral,holds_pair,read_new,read_old,Tagged]

theorem holds_node (k : Nat) (p i j : Fin m) :
    Holds r θ (binary k p i j).body ↔ Node r k (θ p) (θ i) (θ j) := by
  change Holds r θ (existsF (conj (orderedPair (fresh m) (u i) (u j))
    (tag k (u p) (fresh m)))).body ↔ _
  simp only [holds_ex,holds_conj,holds_pair,holds_tag,read_new,read_old,Node]

theorem from_language (n F : Fin m) (hl : Holds r θ (language n F).body) :
    Generated r (θ n) (θ F) := by
  rw [language,holds_conj,generated,holds_conj] at hl
  intro i j p
  have g := hl.1.1 i j p
  simp only [holds_arr,holds_conj,holds_mem,holds_disj,holds_node,
    u₃,u₂,read_new,read_old] at g
  exact g

theorem holds_value (R : Binary) (P : α → α → Prop)
    (hr : ∀ {d} (s : Nat → α) (x y : Fin d), Holds r s (R x y).body ↔ P (s x) (s y))
    (s i j : Fin m) :
    Holds r θ (atomValue R s i j).body ↔
      ∃ x y, Entry r (θ s) (θ i) x ∧ Entry r (θ s) (θ j) y ∧ P x y := by
  change Holds r θ (existsF (existsF (conj
    (entry (u₂ s) (u₂ i) (u (fresh m)))
    (conj (entry (u₂ s) (u₂ j) (fresh (m+1)))
      (R (u (fresh m)) (fresh (m+1))))))).body ↔ _
  simp only [holds_ex,holds_conj,holds_entry,hr,u₂,read_new,read_old]

theorem from_rule (k : Nat) (R : Binary) (P : α → α → Prop)
    (hr : ∀ {d} (s : Nat → α) (x y : Fin d), Holds r s (R x y).body ↔ P (s x) (s y))
    (n S s : Fin m) (rule : Holds r θ (atomRule k R n S s).body) :
    Rule r k P (θ n) (θ S) (θ s) := by
  intro i j p
  have g := rule i j p
  simp only [holds_arr,holds_conj,holds_mem,holds_node,holds_equiv,holds_entry,
    holds_value R P hr,u₃,u₂,read_old,read_new] at g
  exact g

theorem from_tarski (n V F S : Fin m) (ht : Holds r θ (tarski n V F S).body) :
    Table r (θ n) (θ V) (θ S) := by
  rw [tarski,holds_conj] at ht
  intro s hs
  have g := ht.2 s
  simp only [holds_arr,holds_maps,holds_conj,read_old,read_new] at g
  have x := (g hs).1
  have y := (g hs).2.1
  have eqn := from_rule 0 eq Eq (fun _ => holds_eq) _ _ _ x
  have inc := from_rule 1 mem r (fun _ => holds_mem) _ _ _ y
  simp only [read_new,read_old] at eqn inc
  exact ⟨eqn,inc⟩

theorem holds_transport (e n s t : Fin m) :
    Holds r θ (transports e n s t).body ↔ Transport r (θ e) (θ n) (θ s) (θ t) := by
  change Holds r θ (univ (arr (mem (fresh m) (u n)) (existsF (existsF
    (conj (entry (u₃ s) (u₂ (fresh m)) (u (fresh (m+1))))
      (conj (entry (u₃ t) (u₂ (fresh m)) (fresh (m+2)))
        (entry (u₃ e) (u (fresh (m+1))) (fresh (m+2))))))))).body ↔ _
  simp only [holds_univ,holds_arr,holds_mem,holds_ex,holds_conj,holds_entry,
    u₃,u₂,read_new,read_old,Transport]

theorem holds_agreement (e n V W F S T : Fin m) :
    Holds r θ (agreement e n V W F S T).body ↔
      Agree r (θ e) (θ n) (θ V) (θ W) (θ F) (θ S) (θ T) := by
  change Holds r θ (univ (arr (mapsTo (fresh m) (u n) (u V))
    (existsF (conj (mapsTo (fresh (m+1)) (u₂ n) (u₂ W))
      (conj (transports (u₂ e) (u₂ n) (u (fresh m)) (fresh (m+1)))
        (univ (arr (mem (fresh (m+2)) (u₃ F))
          (equivF (entry (u₃ S) (fresh (m+2)) (u₂ (fresh m)))
            (entry (u₃ T) (fresh (m+2)) (u (fresh (m+1)))))))))))).body ↔ _
  simp only [holds_univ,holds_arr,holds_maps,holds_ex,holds_conj,holds_transport,
    holds_mem,holds_equiv,holds_entry,u₃,u₂,read_new,read_old,Agree]

#print axioms from_language
#print axioms from_tarski
#print axioms holds_agreement
end LTF.H6.Atomic
