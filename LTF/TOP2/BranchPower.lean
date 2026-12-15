import LTF.TOP2.BranchGrowBound

/-!
# From a bound for traces to a bound for all subsets

The first test compares two arbitrary sets on the raw members of
the domain. Its probes use membership in the matching quotient.
The comparison is an implication for each of the two polarities.
Only one further collection matrix is needed. A proposed subset
is itself a witness for the intersection with the domain, and
extensionality makes this witness unique.
-/
namespace LTF.TOP2.Branch.Merge
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (exF andF iffF)
variable {α : Type} {r : α → α → Prop}

def powerMatrix : Fm := (throughTest (m := 2) 0 1).code.body

theorem freePower : ∀ i, 2 ≤ i → powerMatrix.free i = false :=
  (throughTest (m := 2) 0 1).code.bounded

def carry (f : Fm) : Fm := .imp f (.all 1 (.imp (.eq 1 2) f))

def probes (f : Fm) : Fm :=
  .all 0 (.all 1 (.imp (.mem 0 4) (.imp (.eq 1 3)
    (andF (carry f) (carry (.neg f))))))

def powerFor (f : Fm) : Fm :=
  .all 4 (exF 5 (.all 2 (exF 3 (andF (.mem 3 5) (probes f)))))

def powerTest := powerFor powerMatrix

private theorem closedFor (f : Fm) (free : ∀ i, 2 ≤ i → f.free i = false)
    (i : Nat) : (powerFor f).free i = false := by
  rcases Nat.lt_or_ge i 2 with l|h
  · have few : i = 0 ∨ i = 1 := by omega
    rcases few with rfl|rfl <;> simp [powerFor,probes,carry,exF,andF,Fm.free]
  by_cases h2 : i = 2
  · subst i
    simp [powerFor,probes,carry,exF,andF,Fm.free,free 2 h]
  by_cases h3 : i = 3
  · subst i
    simp [powerFor,probes,carry,exF,andF,Fm.free,free 3 h]
  by_cases h4 : i = 4
  · subst i
    simp [powerFor,probes,carry,exF,andF,Fm.free,free 4 h]
  by_cases h5 : i = 5
  · subst i
    simp [powerFor,probes,carry,exF,andF,Fm.free,free 5 h]
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [powerFor,probes,carry,exF,andF,Fm.free,free i h,h0,h1,h2,h3,h4,h5]

theorem powerClosed : ∀ i, powerTest.free i = false :=
  closedFor powerMatrix freePower

def crop : Fm := .all 3 (iffF (.mem 3 1) (andF (.mem 3 0) (.mem 3 2)))

private theorem cropAt (a z y : α) :
    Holds r (setAt (setAt (fun _ => a) 0 z) 1 y) crop ↔
      ∀ x, r x y ↔ r x z ∧ r x a := by
  unfold crop
  change (∀ x, Holds r (setAt (setAt (setAt (fun _ => a) 0 z) 1 y) 3 x)
    (iffF (.mem 3 1) (andF (.mem 3 0) (.mem 3 2)))) ↔ _
  simp only [B.holds_iffF,B.holds_andF]
  <;> rfl

namespace Base
variable (L : Base r)

theorem atPower (θ : Nat → α) :
    Holds r θ powerMatrix ↔ L.mem (L.cls (θ 0)) (L.cls (θ 1)) :=
  ((throughTest (m := 2) 0 1).eval α r θ).trans L.atPair.symm

private theorem bothProbes (θ : Nat → α) (x : α)
    (law : Holds r θ (probes powerMatrix)) (hx : r x (θ 4)) :
    L.mem (L.cls x) (L.cls (θ 3)) ↔ L.mem (L.cls x) (L.cls (θ 2)) := by
  let σ := setAt (setAt θ 0 x) 1 (θ 3)
  have h : Holds r σ (andF (carry powerMatrix) (carry (.neg powerMatrix))) :=
    law x (θ 3) hx rfl
  rw [B.holds_andF] at h
  have left : Holds r σ powerMatrix ↔ L.mem (L.cls x) (L.cls (θ 3)) := L.atPower σ
  have right : Holds r (setAt σ 1 (θ 2)) powerMatrix ↔
      L.mem (L.cls x) (L.cls (θ 2)) := L.atPower _
  constructor
  · exact fun e => right.mp (h.1 (left.mpr e) (θ 2) rfl)
  intro e
  apply Classical.byContradiction
  intro no
  have deny : Holds r σ (.neg powerMatrix) := fun t => no (left.mp t)
  exact h.2 deny (θ 2) rfl (right.mpr e)

theorem traces (law : B.Valid r powerTest) (a : α) :
    ∃ b, ∀ y, ∃ z, r z b ∧ ∀ x, r x a →
      (L.mem (L.cls x) (L.cls z) ↔ L.mem (L.cls x) (L.cls y)) := by
  let θ := setAt (fun _ => a) 4 a
  have outer : Holds r θ (exF 5 (.all 2
      (exF 3 (andF (.mem 3 5) (probes powerMatrix))))) := law (fun _ => a) a
  rw [B.holds_exF] at outer
  obtain ⟨b,row⟩ := outer
  refine ⟨b,fun y => ?_⟩
  let σ := setAt (setAt θ 5 b) 2 y
  have inner : Holds r σ (exF 3 (andF (.mem 3 5) (probes powerMatrix))) := row y
  rw [B.holds_exF] at inner
  obtain ⟨z,test⟩ := inner
  rw [B.holds_andF] at test
  exact ⟨z,test.1,fun x hx => L.bothProbes (setAt σ 3 z) x test.2 hx⟩

theorem power (law : B.Valid r powerTest) (col : Collects L.mem crop) :
    Grow.Power L.mem := by
  intro A
  obtain ⟨a,rfl⟩ := L.rep A
  obtain ⟨b,bound⟩ := L.traces law a
  obtain ⟨C,collect⟩ := col (fun _ => L.cls a) (L.cls b)
  refine ⟨C,?_⟩
  intro Y sub
  obtain ⟨y,rfl⟩ := L.rep Y
  obtain ⟨z,zb,trace⟩ := bound y
  have eq : ∀ X, L.mem X (L.cls y) ↔ L.mem X (L.cls z) ∧ L.mem X (L.cls a) := by
    intro X
    constructor
    · intro hit
      have ax := sub X hit
      obtain ⟨x,hx,rfl⟩ := L.mem_cls.mp ax
      exact ⟨(trace x hx).mpr hit,L.edge hx⟩
    rintro ⟨hit,ax⟩
    obtain ⟨x,hx,rfl⟩ := L.mem_cls.mp ax
    exact (trace x hx).mp hit
  obtain ⟨W,wc,cut⟩ := collect (L.cls z) (L.cls y) (L.edge zb)
    ((cropAt (r := L.mem) (L.cls a) (L.cls z) (L.cls y)).mpr eq)
  have found : W = L.cls y := L.extensional
    (fun X => ((cropAt (r := L.mem) (L.cls a) (L.cls z) W).mp cut X).trans (eq X).symm)
  exact found ▸ wc

end Base
#print axioms powerClosed
#print axioms Base.traces
#print axioms Base.power
end LTF.TOP2.Branch.Merge
