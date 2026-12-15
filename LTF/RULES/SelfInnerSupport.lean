import LTF.H6.FreeReadback
import LTF.RULES.SelfInnerAtoms

/-! A finite standard support includes Boolean leaves inside every
universal body. Assigning actual truth to this support then respects
every self-instantiation constraint whose root was prescribed. -/
namespace LTF.RULES.SelfInner.Sound
open LTF.A.Model LTF.H6
open Readback (binary unary Matches)
open Free.Sound (leaves evaluate insertAll Agrees)
variable {M : Type} [Ops M] [IsPA M] {h : M}

def rich : B.Fm → List B.Fm
  | .eq i j => [.eq i j]
  | .mem i j => [.mem i j]
  | .neg a => rich a
  | .imp a d => rich a ++ rich d
  | .all i a => .all i a :: rich a

theorem narrow (a : B.Fm) : ∀ q, q ∈ leaves a → q ∈ rich a := by
  induction a with
  | eq i j => exact fun _ hit => hit
  | mem i j => exact fun _ hit => hit
  | neg a ih => exact ih
  | imp a d ih jh =>
    intro q hit
    exact (List.mem_append.mp hit).elim
      (fun l => List.mem_append.mpr (.inl (ih q l)))
      (fun r => List.mem_append.mpr (.inr (jh q r)))
  | all i a =>
    intro q hit
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hit))

theorem richLeaf (a : B.Fm) : ∀ q, q ∈ rich a → Free.Leaf (num q.code : M) := by
  induction a with
  | eq i j =>
    intro q hit
    have eq := List.mem_singleton.mp hit
    rw [eq,B.Fm.code,binary]
    exact ⟨_,_,.inl rfl⟩
  | mem i j =>
    intro q hit
    have eq := List.mem_singleton.mp hit
    rw [eq,B.Fm.code,binary]
    exact ⟨_,_,.inr (.inl rfl)⟩
  | neg a ih => exact ih
  | imp a d ih jh =>
    intro q hit
    exact (List.mem_append.mp hit).elim (ih q) (jh q)
  | all i a ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | below
    · rw [B.Fm.code,binary]
      exact ⟨_,_,.inr (.inr rfl)⟩
    · exact ih q below

theorem bodyLeaves (a : B.Fm) :
    ∀ i b, B.Fm.all i b ∈ rich a →
      ∀ q, q ∈ leaves b → q ∈ rich a := by
  induction a with
  | eq j k =>
    intro i b hit
    have impossible := List.mem_singleton.mp hit
    cases impossible
  | mem j k =>
    intro i b hit
    have impossible := List.mem_singleton.mp hit
    cases impossible
  | neg a ih => exact ih
  | imp a d ih jh =>
    intro i b hit q leaf
    exact (List.mem_append.mp hit).elim
      (fun l => List.mem_append.mpr (.inl (ih i b l q leaf)))
      (fun r => List.mem_append.mpr (.inr (jh i b r q leaf)))
  | all j a ih =>
    intro i b hit q leaf
    rcases List.mem_cons.mp hit with eq | below
    · cases eq
      exact List.mem_cons.mpr (.inr (narrow a q leaf))
    · exact List.mem_cons.mpr (.inr (ih i b below q leaf))

theorem setAtSelf (θ : Nat → Obj h) (i : Nat) : B.Fm.setAt θ i (θ i) = θ := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [B.Fm.setAt]
  · simp [B.Fm.setAt,eq]

theorem trueBody {p s cut e t i y : M} (a q : B.Fm) (θ : Nat → Obj h)
    (table : Free.Compatible p s cut e t)
    (given : ∀ r ∈ rich a, lt (num r.code) cut →
      (bit t (num r.code) ↔ B.Fm.Holds rel θ r))
    (included : q ∈ rich a) (eq : Diagonal.atom 4 i y = num q.code)
    (truth : B.Fm.Holds rel θ q) (small : lt y cut) : bit t y := by
  cases q with
  | eq j k =>
    rw [B.Fm.code,binary] at eq
    have bad : 4 = 0 := num_inj.mp (pair_inj eq).1
    omega
  | mem j k =>
    rw [B.Fm.code,binary] at eq
    have bad : 4 = 1 := num_inj.mp (pair_inj eq).1
    omega
  | neg q =>
    rw [B.Fm.code,unary] at eq
    have bad : 4 = 2 := num_inj.mp (pair_inj eq).1
    omega
  | imp q r =>
    rw [B.Fm.code,binary] at eq
    have bad : 4 = 3 := num_inj.mp (pair_inj eq).1
    omega
  | all j q =>
    rw [B.Fm.code,binary] at eq
    have bodyEq : y = num q.code := (pair_inj (pair_inj (pair_inj eq).2).2).1
    subst y
    have body : B.Fm.Holds rel θ q := by
      simpa only [setAtSelf] using truth (θ j)
    exact (evaluate q θ table small
      (fun r leaf low => given r (bodyLeaves a j q included r leaf) low)).mpr body

#print axioms richLeaf
#print axioms trueBody
end LTF.RULES.SelfInner.Sound
