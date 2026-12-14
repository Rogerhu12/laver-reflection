import LTF.TOP2.BranchBill
import LTF.TOP2.Update

/-!
# Positive literals on a single signed certificate

All requested formulas use the same bit tape, including any
additional syntax trees in ps. A positive observation only uses its
root address once that address is in range. One fixed arithmetic
predicate reads the quotient, its extra signs and its represented
sets. Minimality is asserted for represented sets only.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open Compile (positiveF atPositive checkAnd)
variable {M : Type} [Ops M] (zs : List ZAx) (ps : List Fm) (ρ : Fin 8 → M)

def five : List ZAx := [.ext,.empty,.pair,.infinity,.foundation]

def formulas := zs.map ZAx.form ++ ps

def roots : List ZAx → Form 10
  | [] => .eq (.var 0) (.var 0)
  | z :: tail => .and (positiveF (fun _ => .num 0) z.form) (roots tail)

def selected := Form.and (gate (formulas zs ps)) (roots zs)

def origin (_ : Nat) : M := num 0

def Evidence (k : M) (u : M → Prop) :=
  Equalities k u ∧ AcyclicPair k u ∧ (∀ p ∈ ps, Signed k u p) ∧
    ∀ z ∈ zs, Positive origin z.form k u

theorem atRoots (k u : M) :
    check (roots zs) ρ k u ↔ ∀ z ∈ zs, Positive origin z.form k (bit u) := by
  induction zs with
  | nil =>
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => rfl⟩
  | cons z zs ih =>
    rw [roots,checkAnd,atPositive,ih]
    constructor
    · rintro ⟨yes,tail⟩ a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact yes
      · exact tail a ha
    · exact fun h => ⟨h z (.head _),fun a m => h a (.tail _ m)⟩

theorem formula {z : ZAx} (h : z ∈ zs) : z.form ∈ formulas zs ps :=
  List.mem_append.mpr (.inl (List.mem_map.mpr ⟨z,h,rfl⟩))

theorem seen {k u : M} (g : check (gate ps) ρ k u) :
    Equalities k (bit u) ∧ AcyclicPair k (bit u) ∧ ∀ p ∈ ps, Signed k (bit u) p := by
  obtain ⟨K,r,_,_,s⟩ := (Demand.atFamily (schedule ps) (checks ps).lift.lift ρ k u).mp g
  rw [Demand.point,sat_lift,sat_lift,atChecks] at s
  exact s

theorem certify {k u : M} (g : check (gate (formulas zs ps)) ρ k u)
    (pos : ∀ z ∈ zs, lt (address z.form origin) k → bit u (address z.form origin)) :
    check (selected zs ps) ρ k u := by
  rw [selected,checkAnd,atRoots]
  exact ⟨g,fun z hz => ⟨(seen _ ρ g).2.2 z.form (formula zs ps hz),pos z hz⟩⟩

theorem evidence {k u : M} (g : check (selected zs ps) ρ k u) :
    Evidence zs ps k (bit u) := by
  rw [selected,checkAnd,atRoots] at g
  obtain ⟨eq,acyclic,extra⟩ := seen _ ρ g.1
  exact ⟨eq,acyclic,fun p h => extra p (List.mem_append.mpr (.inr h)),g.2⟩

variable [IsPA M]

theorem trace (l : Late (check (selected zs ps) ρ)) :
    Traced (signal (readF (selected zs ps)) ρ) (Evidence zs ps) := by
  have e : signal (readF (selected zs ps)) ρ = Read (check (selected zs ps) ρ) :=
    funext (fun i => propext (atRead _ ρ i))
  rw [e]
  exact Traced.ofLate l (LabelProfiles.binary _ ρ) (fun _ _ => evidence zs ps ρ)

theorem valid {v : M → Prop} (s : Traced v (Evidence zs ps))
    (t : Traced v Equalities) {z : ZAx} (hz : z ∈ zs) :
    B.Valid (Equalities.mem t) z.form :=
  (Equalities.atoms t).valid (z := z) (θ := origin)
    (s.map (fun _ _ h => h.2.2.2 z hz))

/-- The three fields below are literally SetExt, Rows.two and
StageRows.minimal. No minimum for arbitrary arithmetic subclasses
is claimed. -/
theorem fields {v : M → Prop} (s : Traced v (Evidence five ps)) (t : Traced v Equalities) :
    Update.SetExt (Equalities.mem t) ∧
    (∀ x y, ∃ p, G.Double (Equalities.mem t) x y p) ∧
    ∀ D, (∃ i, Equalities.mem t i D) →
      ∃ i, Equalities.mem t i D ∧ ∀ j, Equalities.mem t j i → ¬ Equalities.mem t j D := by
  have law := fun (z : ZAx) (h : z ∈ five) => valid five ps s t h
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have f := law .ext (.head _) (fun _ => x) x y
    simp [B.Fm.Holds,B.holds_iffF,B.Fm.setAt] at f
    exact f h
  · intro x y
    have f := law .pair (.tail _ (.tail _ (.head _))) (fun _ => x) x y
    simp [B.holds_exF,B.Fm.Holds,B.holds_iffF,B.holds_orF,B.Fm.setAt] at f
    exact f
  · rintro D ⟨i,hi⟩
    have f := law .foundation (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (fun _ => D) D (fun no => no i hi)
    simp [B.holds_exF,B.holds_andF,B.Fm.Holds,B.Fm.setAt] at f
    exact f

#print axioms certify
#print axioms trace
#print axioms fields
end LTF.TOP2.Branch.Bill