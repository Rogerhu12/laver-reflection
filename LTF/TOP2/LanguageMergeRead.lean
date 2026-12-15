import LTF.TOP2.BranchMergePull
import LTF.TOP2.BranchReading
import LTF.TOP2.BranchCodes

/-!
# Arithmetic reading of the entire extensional quotient

Both atomic questions are evaluated through the same branch formula.
The two parameters of each test are bound after the address, which
allows the original levels constructor to keep its lower row, copy,
boundary equation and six slots.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B.ArithGraph (Scoped)
open LTF.TOP3.Reading (index)
variable {M α : Type} [Ops M] {π : M → α} {r : α → α → Prop}

private def insert (q : Form 10) : Form 11 :=
  q.sub (Fin.cases (.var 0) (Fin.cases (.var 1) (fun i => .var (param 3 i))))

private def probe (i : Nat) (q : Form 10) : Form 9 :=
  .ex (.ex (.and (.eq (.var 2) (Compile.entry i (.var 0) (.var 1))) (insert q)))

private theorem atInsert (ρ : Fin 8 → M) (q : Form 10) (x y z : M) :
    sat (ext x (ext y (ext z ρ))) (insert q) ↔ sat (ext x (ext y ρ)) q := by
  rw [insert,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ q)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

def question (v : Form 9) (q : Scoped 2) := Top.part (levels v (.num 0)) 2 q

def wrapper (v : Form 9) : Form 9 :=
  .imp (.neg (probe 0 (question v (sameTest (m := 2) 1 0).code)))
    (probe 1 (question v (throughTest (m := 2) 1 0).code))

variable [IsPA M]

private theorem atProbe (ρ : Fin 8 → M) (i j : Nat) (q : Form 10) (x y : M) :
    signal (probe i q) ρ (atom j x y) ↔ j = i ∧ sat (ext x (ext y ρ)) q := by
  simp only [signal,probe,sat_ex,sat_and,atInsert]
  change (∃ b a, atom j x y = atom i a b ∧ sat (ext a (ext b ρ)) q) ↔ _
  constructor
  · rintro ⟨b,a,h,f⟩
    obtain ⟨e,rfl,rfl⟩ := Raw.components.mp h
    exact ⟨e,f⟩
  rintro ⟨rfl,h⟩
  exact ⟨_,_,rfl,h⟩

theorem atWrapper (v : Form 9) (ρ : Fin 8 → M) (i : Nat) (x y : M) :
    signal (wrapper v) ρ (atom i x y) ↔
      (i = 0 ∧ sat (ext x (ext y ρ)) (question v (sameTest (m := 2) 1 0).code)) ∨
      (i = 1 ∧ sat (ext x (ext y ρ)) (question v (throughTest (m := 2) 1 0).code)) := by
  change (¬ signal (probe 0 (question v (sameTest (m := 2) 1 0).code)) ρ (atom i x y) →
    signal (probe 1 (question v (throughTest (m := 2) 1 0).code)) ρ (atom i x y)) ↔ _
  rw [atProbe,atProbe]
  exact ⟨fun h => Classical.byCases Or.inl (fun e => Or.inr (h e)),fun h e => h.resolve_left e⟩

variable {v : Form 9} {ρ : Fin 8 → M}

private theorem atQuestion (v : Form 9) (ρ : Fin 8 → M) (A : Atoms (signal v ρ) π r)
    (q : Scoped 2) (x y : M) :
    sat (ext x (ext y ρ)) (question v q) ↔
      B.Fm.Holds r (fun i => π (ext x (ext y ρ) (index 2 i))) q.body :=
  (reading v (.num 0) ρ A).part q _ _ rfl (fun _ => rfl)

theorem Base.atoms (L : Base r) (A : Atoms (signal v ρ) π r) :
    Atoms (signal (wrapper v) ρ) (L.cls ∘ π) L.mem where
  onto := by
    intro X
    obtain ⟨x,rfl⟩ := L.rep X
    obtain ⟨i,rfl⟩ := A.onto x
    exact ⟨i,rfl⟩
  eq := by
    intro x y
    have h := ((atQuestion v ρ A (sameTest (m := 2) 1 0).code x y).trans
      ((sameTest (m := 2) 1 0).eval α r _)).trans (L.eq_cls (x := π x) (y := π y)).symm
    refine (atWrapper v ρ 0 x y).trans ⟨?_,fun e => .inl ⟨rfl,h.mpr e⟩⟩
    rintro (⟨_,t⟩|⟨e,_⟩)
    · exact h.mp t
    exact ((by decide : (0 : Nat) ≠ 1) e).elim
  mem := by
    intro x y
    have h := ((atQuestion v ρ A (throughTest (m := 2) 1 0).code x y).trans
      ((throughTest (m := 2) 1 0).eval α r _)).trans (L.atPair (x := π x) (y := π y)).symm
    refine (atWrapper v ρ 1 x y).trans ⟨?_,fun e => .inr ⟨rfl,h.mpr e⟩⟩
    rintro (⟨e,_⟩|⟨_,t⟩)
    · exact ((by decide : (1 : Nat) ≠ 0) e).elim
    exact h.mp t

def Base.reading (L : Base r) (A : Atoms (signal v ρ) π r) (c : Term 8) :
    TOP3.Reading (levels (wrapper v) c) ρ L.mem :=
  Branch.reading (wrapper v) c ρ (L.atoms A)

#print axioms atWrapper
#print axioms Base.atoms
#print axioms Base.reading
end LTF.TOP2.Branch.Merge
