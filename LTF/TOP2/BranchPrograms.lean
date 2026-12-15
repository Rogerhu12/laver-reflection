import LTF.TOP2.BranchQueries

/-!
# Extra closed positive tests and transitive covers

The list of extra closed sentences is scheduled before any trial,
in addition to the original checked ZF roots and the arbitrary
signed formulas. A single separation matrix in the same list of
axioms converts a transitive cover into a real union operation.
-/
namespace LTF.TOP2.Branch.Bill
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open Compile (positiveF atPositive checkAnd)
variable {M : Type} [Ops M] (zs : List ZAx) (ps fs : List Fm) (ρ : Fin 8 → M)

def affirm : List Fm → Form 10
  | [] => .eq (.var 0) (.var 0)
  | p :: tail => .and (positiveF (fun _ => .num 0) p) (affirm tail)

def program := Form.and (selected zs (fs ++ ps)) (affirm fs)

theorem atAffirm (k u : M) :
    check (affirm fs) ρ k u ↔ ∀ p ∈ fs, Positive origin p k (bit u) := by
  induction fs with
  | nil =>
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => rfl⟩
  | cons p fs ih =>
    rw [affirm,checkAnd,atPositive,ih]
    constructor
    · rintro ⟨a,b⟩ q m
      rcases List.mem_cons.mp m with rfl|m
      · exact a
      exact b _ m
    exact fun h => ⟨h _ (.head _),fun q l => h q (.tail _ l)⟩

theorem pay {k u : M}
    (g : check (gate (formulas zs (fs ++ ps))) ρ k u)
    (ax : ∀ z ∈ zs, lt (address z.form origin) k → bit u (address z.form origin))
    (extra : ∀ p ∈ fs, lt (address p origin) k → bit u (address p origin)) :
    check (program zs ps fs) ρ k u := by
  rw [program,checkAnd,atAffirm]
  refine ⟨certify zs _ ρ g ax,fun p hp => ⟨(seen _ ρ g).2.2 p ?_,extra p hp⟩⟩
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hp)))

variable [IsPA M]

theorem collect (l : Late (check (program zs ps fs) ρ)) :
    let v := signal (readF (program zs ps fs)) ρ
    Traced v (Evidence zs ps) ∧ ∀ p ∈ fs, Traced v (Positive origin p) := by
  have e : signal (readF (program zs ps fs)) ρ = Read (check (program zs ps fs) ρ) :=
    funext (fun i => propext (atRead _ ρ i))
  change Traced (signal (readF (program zs ps fs)) ρ) (Evidence zs ps) ∧
    ∀ p ∈ fs, Traced (signal (readF (program zs ps fs)) ρ) (Positive origin p)
  rw [e]
  constructor
  · apply Traced.ofLate l (LabelProfiles.binary _ ρ)
    intro k u h
    rw [program,checkAnd] at h
    obtain ⟨equ,cyc,sign,ax⟩ := evidence zs _ ρ h.1
    exact ⟨equ,cyc,fun p hp => sign p (List.mem_append.mpr (.inr hp)),ax⟩
  intro p hp
  apply Traced.ofLate l (LabelProfiles.binary _ ρ)
  intro k u h
  rw [program,checkAnd,atAffirm] at h
  exact h.2 p hp

theorem closedValid {v : M → Prop} {p : Fm} (cl : ∀ i, p.free i = false)
    (t : Traced v Equalities) (s : Traced v (Positive origin p)) :
    B.Valid (Equalities.mem t) p := by
  intro η
  refine (B.Fm.holds_congr p (s := Equalities.obj t ∘ origin) (t := η) ?_).mp
    ((Equalities.atoms t).positive s)
  intro i hi
  rw [cl] at hi
  contradiction

open B.ZFHelpers (exF andF)
variable {α : Type} {r : α → α → Prop}

def flatten : Fm := exF 2 (andF (.mem 2 1) (.mem 0 2))

theorem flattenAt
    (cover : ∀ x, ∃ t, r x t ∧ G.Closed r t)
    (cut : B.Valid r (ZAx.sep flatten).form) (x : α) :
    ∃ a, ∀ z, r z a ↔ ∃ y, r y x ∧ r z y := by
  obtain ⟨t,xt,cl⟩ := cover x
  obtain ⟨a,f⟩ := separate (p := flatten) cut (fun _ => x) t
  simp [flatten,B.holds_exF,B.holds_andF,B.Fm.Holds,B.Fm.setAt] at f
  refine ⟨a,fun z => ⟨fun h => ((f z).mp h).2,?_⟩⟩
  rintro ⟨y,yx,zy⟩
  exact (f z).mpr ⟨cl y (cl x xt y yx) z zy,y,yx,zy⟩

theorem readUnion
    (un : ∀ x, ∃ a, ∀ z, r z a ↔ ∃ y, r y x ∧ r z y) :
    B.Valid r ZAx.union.form := by
  intro θ
  simp [ZAx.form,B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.Holds,B.Fm.setAt]
  exact un

theorem join
    (two : ∀ x y, ∃ p, G.Double r x y p)
    (un : ∀ x, ∃ a, ∀ z, r z a ↔ ∃ y, r y x ∧ r z y)
    (x y : α) : G.Row r (fun z => r z x ∨ r z y) := by
  obtain ⟨p,e⟩ := two x y
  obtain ⟨a,f⟩ := un p
  refine ⟨a,fun z => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨u,h,k⟩ := (f z).mp m
    rcases (e u).mp h with rfl|rfl
    · exact .inl k
    exact .inr k
  intro m
  apply (f z).mpr
  rcases m with h|h
  · exact ⟨x,(e x).mpr (.inl rfl),h⟩
  exact ⟨y,(e y).mpr (.inr rfl),h⟩

#print axioms flattenAt
#print axioms readUnion
#print axioms join
#print axioms pay
#print axioms collect
#print axioms closedValid
end LTF.TOP2.Branch.Bill