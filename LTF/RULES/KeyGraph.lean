import LTF.RULES.KeyNames

/-! Actual-value syntax keys by an internally finite traversal graph.
All constructors are processed, even when a child is malformed; only
unrecognized nodes are retained unchanged. No truth bits are stored. -/
namespace LTF.RULES.Key
open Laver.Arith
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Constructor negCode atomT negativeT headF sat_head val_atom val_negative bitF sat_bitF)
open Aliases (Adds addsF sat_adds)
open Names.Code (alt sat_alt)
variable {M : Type} [Ops M] {n : Nat}

def Has (t u c d : M) := mark t (pair u c) d

def Rule (e t u c d : M) :=
  (¬ Constructor c ∧ c = d) ∨
  ∃ i j k l, (Index u e i k ∧ Index u e j l ∧
    ((c = atom 0 i j ∧ d = atom 0 k l) ∨ (c = atom 1 i j ∧ d = atom 1 k l))) ∨
  (c = negCode i ∧ d = negCode k ∧ Has t u i k) ∨
  (c = atom 3 i j ∧ d = atom 3 k l ∧ Has t u i k ∧ Has t u j l) ∨
  (c = atom 4 i j ∧ d = atom 4 (boundKey i) l ∧ Adds u i k ∧ Has t k j l)

def Closed (e t : M) := ∀ u c d, Has t u c d → Rule e t u c d
def Graph (u e c d : M) := ∃ t, Has t u c d ∧ Closed e t

def hasF (t u c d : Term n) : Form n :=
  bitF t (B.Internal.pairT u c) d

def nodeF (e t u c d i j k l : Term n) : Form n :=
  let atoms := alt (.and (.eq c (atomT 0 i j)) (.eq d (atomT 0 k l)))
    (.and (.eq c (atomT 1 i j)) (.eq d (atomT 1 k l)))
  let leaves := Form.and (indexF u e i k) (.and (indexF u e j l) atoms)
  let neg := Form.and (.eq c (negativeT i))
    (.and (.eq d (negativeT k)) (hasF t u i k))
  let imp := Form.and (.eq c (atomT 3 i j))
    (.and (.eq d (atomT 3 k l)) (.and (hasF t u i k) (hasF t u j l)))
  let binder := Form.and (.eq c (atomT 4 i j))
    (.and (.eq d (atomT 4 (boundT i) l)) (.and (addsF u i k) (hasF t k j l)))
  alt leaves (alt neg (alt imp binder))

def ruleF (e t u c d : Term n) : Form n :=
  alt (.and (.neg (headF c)) (.eq c d))
    (.ex (.ex (.ex (.ex (nodeF e.lift.lift.lift.lift t.lift.lift.lift.lift
      u.lift.lift.lift.lift c.lift.lift.lift.lift d.lift.lift.lift.lift
      (.var 3) (.var 2) (.var 1) (.var 0))))))

def closedF (e t : Term n) : Form n :=
  .all (.all (.all (.imp (hasF t.lift.lift.lift (.var 2) (.var 1) (.var 0))
    (ruleF e.lift.lift.lift t.lift.lift.lift (.var 2) (.var 1) (.var 0)))))

def graphF (u e c d : Term n) : Form n :=
  .ex (.and (hasF (.var 0) u.lift c.lift d.lift) (closedF e.lift (.var 0)))

variable [IsPA M] {e u t s c d : M}

theorem sat_has (ρ : Fin n → M) (t u c d : Term n) :
    sat ρ (hasF t u c d) ↔ Has (val ρ t) (val ρ u) (val ρ c) (val ρ d) :=
  sat_bitF ρ t (B.Internal.pairT u c) d

theorem sat_rule (ρ : Fin n → M) (e t u c d : Term n) :
    sat ρ (ruleF e t u c d) ↔ Rule (val ρ e) (val ρ t) (val ρ u) (val ρ c) (val ρ d) := by
  simp only [ruleF,nodeF,sat_ex,sat_alt,sat_and,sat,sat_head,sat_index,sat_adds,
    sat_has,val_lift,val_atom,val_negative,val_bound]
  <;> rfl

theorem sat_graph (ρ : Fin n → M) (u e c d : Term n) :
    sat ρ (graphF u e c d) ↔ Graph (val ρ u) (val ρ e) (val ρ c) (val ρ d) := by
  simp only [graphF,closedF,sat_ex,sat_and,sat,sat_has,sat_rule,val_lift]
  <;> rfl

theorem defGraph : Definable₄ (Graph (M := M)) := by
  let f : Form 4 := graphF (.var 0) (.var 1) (.var 2) (.var 3)
  have eq : (fun ρ : Fin 4 → M => sat ρ f) = (fun ρ => Graph (ρ 0) (ρ 1) (ρ 2) (ρ 3)) :=
    funext (fun ρ => propext (sat_graph ρ (.var 0) (.var 1) (.var 2) (.var 3)))
  unfold Definable₄
  rw [← eq]
  exact Cutoff.dp_sat f (fun ρ => ρ) (fun i => dt_var i)

omit [IsPA M] in
theorem Rule.mono (f : Rule e t u c d) (h : ∀ u c d, Has t u c d → Has s u c d) :
    Rule e s u c d := by
  rcases f with a|⟨i,j,k,l,p|⟨q,r,w⟩|⟨q,r,x,y⟩|⟨q,r,a,w⟩⟩
  · exact .inl a
  · exact .inr ⟨i,j,k,l,.inl p⟩
  · exact .inr ⟨i,j,k,l,.inr (.inl ⟨q,r,h _ _ _ w⟩)⟩
  · exact .inr ⟨i,j,k,l,.inr (.inr (.inl ⟨q,r,h _ _ _ x,h _ _ _ y⟩))⟩
  · exact .inr ⟨i,j,k,l,.inr (.inr (.inr ⟨q,r,a,h _ _ _ w⟩))⟩

theorem merge (a : Closed e t) (b : Closed e s) :
    ∃ r, Closed e r ∧ (∀ u c d, Has t u c d → Has r u c d) ∧
      ∀ u c d, Has s u c d → Has r u c d := by
  obtain ⟨r,h⟩ := Join.combine t s
  have l : ∀ u c d, Has t u c d → Has r u c d :=
    fun _ _ _ x => (h _ _).mpr (.inl x)
  have k : ∀ u c d, Has s u c d → Has r u c d :=
    fun _ _ _ x => (h _ _).mpr (.inr x)
  refine ⟨r,?_,l,k⟩
  intro u c d m
  exact ((h _ _).mp m).elim (fun f => (a _ _ _ f).mono l) (fun f => (b _ _ _ f).mono k)

theorem record (a : Closed e t) (h : Rule e t u c d) : Graph u e c d := by
  obtain ⟨v,b⟩ := Diagonal.singleton (pair u c) d
  obtain ⟨r,w⟩ := Join.combine t v
  have keep : ∀ u c d, Has t u c d → Has r u c d :=
    fun _ _ _ x => (w _ _).mpr (.inl x)
  refine ⟨r,(w _ _).mpr (.inr ((b _ _).mpr ⟨rfl,rfl⟩)),?_⟩
  intro i j k m
  rcases (w _ _).mp m with g|g
  · exact (a _ _ _ g).mono keep
  obtain ⟨eq,rfl⟩ := (b _ _).mp g
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  exact h.mono keep

theorem empty (e : M) : Closed e (num 0) :=
  fun _ _ _ h => (not_lt_zero _ (Names.bit_lt h)).elim

/-- Arithmetic totality even on unrecognized constructors, which are
left unchanged. No decision on a malformed formula is made here. -/
theorem total (e c : M) : ∀ u, ∃ d, Graph u e c d := by
  have dp : Definable (fun z => ∀ u, ∃ d, Graph u e z d) := by
    unfold Definable
    apply dp_all
    apply dp_ex
    apply app₄ defGraph <;> definable
  apply strong_induction_on c dp
  intro z ih u
  by_cases f : Constructor z
  · cases f with
    | eq i j =>
      obtain ⟨k,x⟩ := indexExists u e i
      obtain ⟨l,y⟩ := indexExists u e j
      exact ⟨_,record (empty e) (.inr ⟨i,j,k,l,.inl ⟨x,y,.inl ⟨rfl,rfl⟩⟩⟩)⟩
    | mem i j =>
      obtain ⟨k,x⟩ := indexExists u e i
      obtain ⟨l,y⟩ := indexExists u e j
      exact ⟨_,record (empty e) (.inr ⟨i,j,k,l,.inl ⟨x,y,.inr ⟨rfl,rfl⟩⟩⟩)⟩
    | neg i =>
      obtain ⟨k,t,v,a⟩ := ih i (Choice.negSmall _) u
      exact ⟨_,record a (.inr ⟨i,i,k,k,.inr (.inl ⟨rfl,rfl,v⟩)⟩)⟩
    | imp i j =>
      obtain ⟨k,t,v,a⟩ := ih i (Choice.leftSmall _ _ _) u
      obtain ⟨l,s,w,b⟩ := ih j (Choice.rightSmall _ _ _) u
      obtain ⟨r,g,h₁,h₂⟩ := merge a b
      exact ⟨_,record g (.inr ⟨i,j,k,l,.inr (.inr (.inl ⟨rfl,rfl,h₁ _ _ _ v,h₂ _ _ _ w⟩))⟩)⟩
    | all i j =>
      obtain ⟨v,g⟩ := Aliases.fresh u i
      obtain ⟨l,s,w,b⟩ := ih j (Choice.rightSmall _ _ _) v
      exact ⟨_,record b (.inr ⟨i,j,v,l,.inr (.inr (.inr ⟨rfl,rfl,g,w⟩))⟩)⟩
  · exact ⟨z,record (empty e) (.inl ⟨f,rfl⟩)⟩

theorem totalPA (u e c : Term n) :
    Proof [] (.ex (graphF u.lift e.lift c.lift (.var 0))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_ex]
  obtain ⟨d,h⟩ := total (val ρ e) (val ρ c) (val ρ u)
  refine ⟨d,?_⟩
  rw [sat_graph,val_lift,val_lift,val_lift]
  exact h

#print axioms totalPA
end LTF.RULES.Key
