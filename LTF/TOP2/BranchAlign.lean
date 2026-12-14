import LTF.TOP2.BranchSlots

/-!
# Matching the compiled commands across an assignment edit

These are the constructor rules used by the orbit column proofs.
For Fixed use the predicate
  fun a => Relates L P v (Env.Off d b X) a a
and for Renaming use
  fun a c => Relates L P v (Env.Rename d b X Y) a c.
The two atomic rules are ByValue.eqMatch and ByValue.memMatch.
The next two rules use Relates.flip and Relates.imply. Quantifiers
use Env.underOff, Env.underRename and Env.underShadow. In the shadow
case restrict the Off relation along the first projection of Rename.

Only the original command bounds are needed. In particular no extra
command comparing the value of a variable with its new name is read.
-/
namespace LTF.TOP2.Branch.Slots
open LTF.A.Model
open LTF.B (Fm)
open LTF.B.Fm (setAt)
open LTF.LA2.Checker (equal opposite arrow quant)
open LTF.TOP2.Branch.Raw (binder name run compile)
variable {M : Type} [Ops M] {X Y d a b : M}

def Cell (X Y i j : M) := (i ≠ X ∧ i = j) ∨ (i = X ∧ j = Y)

/-- A literal lookup in a pair of assignments related by Env.Rename. -/
theorem Cell.lookup {i j : M} (hit : Cell X Y i j)
    {left right : M → M → Prop}
    (off : ∀ k, k ≠ X → ∀ x, left k x ↔ right k x)
    (value : ∀ x, left X x ↔ right Y x) : ∀ x, left i x ↔ right j x := by
  rcases hit with ⟨ne,rfl⟩|⟨rfl,rfl⟩
  · exact off _ ne
  · exact value

structure Fixed (d X : M) (C : M → Prop) : Prop where
  eqAt : ∀ {i j}, lt (equal i j) d → i ≠ X → j ≠ X → C (equal i j)
  memAt : ∀ {i j}, lt (H.pack 1 [i,j]) d → i ≠ X → j ≠ X → C (H.pack 1 [i,j])
  flip : ∀ {a}, lt (opposite a) d → C a → C (opposite a)
  imply : ∀ {a b}, lt (arrow a b) d → C a → C b → C (arrow a b)
  under : ∀ {i a}, lt (quant i a) d → C a → C (quant i a)

structure Renaming (d X Y : M) (C : M → M → Prop) : Prop where
  eqAt : ∀ {i j l m}, lt (equal i j) d → lt (equal l m) d →
    Cell X Y i l → Cell X Y j m → C (equal i j) (equal l m)
  memAt : ∀ {i j l m}, lt (H.pack 1 [i,j]) d → lt (H.pack 1 [l,m]) d →
    Cell X Y i l → Cell X Y j m → C (H.pack 1 [i,j]) (H.pack 1 [l,m])
  flip : ∀ {a b}, lt (opposite a) d → lt (opposite b) d → C a b →
    C (opposite a) (opposite b)
  imply : ∀ {a b c e}, lt (arrow a b) d → lt (arrow c e) d →
    C a c → C b e → C (arrow a b) (arrow c e)
  under : ∀ {i a b}, lt (quant i a) d → lt (quant i b) d →
    i ≠ X → i ≠ Y → C a b → C (quant i a) (quant i b)
  shadow : ∀ {a}, lt (quant X a) d → C (quant X a) (quant X a)

variable [IsPA M]

private theorem negOperand (h : lt (opposite a) d) : lt a d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h

private theorem leftOperand {j : Nat} (h : lt (H.pack j [a,b]) d) : lt a d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) h

private theorem rightOperand {j : Nat} (h : lt (H.pack j [a,b]) d) : lt b d :=
  lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) h

theorem Fixed.compileAt {C : M → Prop} (f : Fixed d (name Y) C)
    (p : Fm) (φ : Nat → M)
    (fresh : ∀ i, p.free i = true → φ i ≠ name Y)
    (bound : lt (compile p φ) d) : C (compile p φ) := by
  induction p generalizing φ with
  | eq i j =>
    rw [compile] at bound ⊢
    exact f.eqAt bound (fresh i (by simp [Fm.free])) (fresh j (by simp [Fm.free]))
  | mem i j =>
    rw [compile] at bound ⊢
    exact f.memAt bound (fresh i (by simp [Fm.free])) (fresh j (by simp [Fm.free]))
  | neg p ih =>
    rw [compile] at bound ⊢
    exact f.flip bound (ih φ fresh (negOperand bound))
  | imp p q ih jh =>
    rw [compile] at bound ⊢
    exact f.imply bound
      (ih φ (fun i hi => fresh i (by simp [Fm.free,hi])) (leftOperand bound))
      (jh φ (fun i hi => fresh i (by simp [Fm.free,hi])) (rightOperand bound))
  | all i p ih =>
    rw [compile] at bound ⊢
    refine f.under bound (ih (setAt φ i (binder i)) ?_ (rightOperand bound))
    intro j hj
    by_cases e : j = i
    · rw [setAt,if_pos e]
      exact Raw.separate i Y
    · rw [setAt,if_neg e]
      exact fresh j (by simp [Fm.free,e,hj])

private theorem binderNe {i k : Nat} (ne : k ≠ i) :
    binder (M := M) k ≠ binder i :=
  fun e => ne (num_inj.mp (pair_inj e).2)

private theorem align {C : M → M → Prop} {i : Nat}
    (f : Renaming d (binder i) (name Y) C)
    (p : Fm) (φ ψ : Nat → M)
    (atSlot : ∀ j, Cell (binder i) (name Y) (φ j) (ψ j))
    (onlyAt : ∀ j, φ j = binder i → j = i)
    (l : lt (compile p φ) d) (r : lt (compile p ψ) d) :
    C (compile p φ) (compile p ψ) := by
  induction p generalizing φ ψ with
  | eq j k =>
    rw [compile] at l r
    exact f.eqAt l r (atSlot j) (atSlot k)
  | mem j k =>
    rw [compile] at l r
    exact f.memAt l r (atSlot j) (atSlot k)
  | neg p ih =>
    rw [compile] at l r
    exact f.flip l r (ih φ ψ atSlot onlyAt (negOperand l) (negOperand r))
  | imp p q ih jh =>
    rw [compile] at l r
    exact f.imply l r (ih φ ψ atSlot onlyAt (leftOperand l) (leftOperand r))
      (jh φ ψ atSlot onlyAt (rightOperand l) (rightOperand r))
  | all k p ih =>
    rw [compile] at l r
    rw [compile,compile]
    by_cases e : k = i
    · subst k
      have same : setAt φ i (binder i) = setAt ψ i (binder i) := by
        funext j
        by_cases h : j = i
        · simp only [setAt,if_pos h]
        · have g := (Or.resolve_right (atSlot j) (fun a => h (onlyAt j a.1))).2
          simp only [setAt,g]
      rw [same]
      exact f.shadow r
    · refine f.under l r (binderNe e) (Raw.separate k Y)
        (ih _ _ ?_ ?_ (rightOperand l) (rightOperand r))
      · intro j
        by_cases h : j = k
        · simp only [setAt,if_pos h]
          exact .inl ⟨binderNe e,rfl⟩
        · simp only [setAt,if_neg h]
          exact atSlot j
      · intro j
        by_cases h : j = k
        · rw [setAt,if_pos h]
          exact fun b => (binderNe e b).elim
        · rw [setAt,if_neg h]
          exact onlyAt j

/-- This is the body on the bound slot, before a witness is installed. -/
def bodyCode (i : Nat) (p : Fm) (θ : Nat → M) :=
  compile p (setAt (name ∘ θ) i (binder i))

theorem Renaming.instanceAt {C : M → M → Prop} {i : Nat}
    (f : Renaming d (binder i) (name Y) C) (p : Fm) (θ : Nat → M)
    (l : lt (run (.all i p) θ) d) (r : lt (run p (setAt θ i Y)) d) :
    C (bodyCode i p θ) (run p (setAt θ i Y)) := by
  rw [Raw.atUpdate] at r ⊢
  have left : lt (quant (binder i) (bodyCode i p θ)) d := l
  refine align f p (setAt (name ∘ θ) i (binder i)) (setAt (name ∘ θ) i (name Y))
    ?_ ?_ (rightOperand left) r
  · intro j
    by_cases h : j = i
    · simp only [setAt,if_pos h]
      exact .inr ⟨rfl,rfl⟩
    · simp only [setAt,if_neg h]
      exact .inl ⟨(Raw.separate i (θ j)).symm,rfl⟩
  · intro j e
    by_cases h : j = i
    · exact h
    · rw [setAt,if_neg h] at e
      exact (Raw.separate i (θ j) e.symm).elim

#print axioms Fixed.compileAt
#print axioms Renaming.instanceAt
end LTF.TOP2.Branch.Slots
