import LTF.LG2.Labels

/-! G02. Every inhabited raw row contains β(0), and the row of β(0)
is empty. The quantifier in Raw.well tests falling *rows*. This
argument gives no assertion about arbitrary subsets of the labels. -/
namespace LTF.LG2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (a r q source edge cut outside found)
open LTF.G.UnitPA (numeric numeric_spec)
open LTF.Endpoint.Raw (one two)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

/-- Evaluate the endpoint substitutions without unfolding their operands.
The ambient eight slots keep the selected line and the original trial. -/
private theorem binary (k : Nat) (σ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat σ (two k p i j) ↔ sat (ext (σ i) (ext (σ j) (fun t => σ (param k t)))) p := by
  rw [two, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ p)
  funext t
  refine Fin.cases ?_ (fun u => ?_) t
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) u <;> rfl

private theorem unary (ρ : Fin 8 → M) (x t z : M) (p : Form 9) :
    sat (ext x (ext t (ext z ρ))) (one 3 p 0) ↔ sat (ext x ρ) p := by
  rw [one, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ p)
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

variable [IsPA M]

private theorem moveCut (ρ : Fin 8 → M) (z y : M)
    (h : sat (ext y (ext z ρ)) cut) : sat (ext (rootLabel M) (ext z ρ)) cut := by
  rw [cut, sat_ex] at h ⊢
  obtain ⟨p,hp⟩ := h
  rw [sat_and, I.sat_skip] at hp
  refine ⟨p,?_⟩
  rw [sat_and, I.sat_skip, sat_sub, sat_sub]
  refine ⟨hp.1,?_⟩
  exact G.UnitPA.Coded.number_below _ _ _ (num 0) rfl

private theorem moveOutside (ρ : Fin 8 → M) (z y : M)
    (off : ¬ sat (ext z ρ) q.record) (h : sat (ext y (ext z ρ)) outside) :
    sat (ext (rootLabel M) (ext z ρ)) outside := by
  change sat _ source.edge at h
  change sat _ source.edge
  rw [G.UnitPA.Data.edge, sat, sat, source.apply_args] at h ⊢
  intro no
  by_cases n : sat (ext y (ext z ρ)) numeric
  · obtain ⟨u,v,_,e,l⟩ := (numeric_spec ρ y z).mp n
    exact (no ((numeric_spec ρ (rootLabel M) z).mpr
      ⟨num 0,v,rfl,e,lt_of_le_of_lt (zero_le u) l⟩)).elim
  · exact moveRead ρ z _ _ y off (h n)

/-- The same descriptor, route and successful answer suffice on the
record branch. Off that branch we keep the actual outside reader. -/
theorem containsRoot (ρ : Fin 8 → M) (y z : M) (h : sat (ext y (ext z ρ)) edge) :
    sat (ext (rootLabel M) (ext z ρ)) edge := by
  rw [edge, sat_and] at h ⊢
  constructor
  · intro hz
    have recY := (sat_lift (ext z ρ) y q.record).mpr ((sat_lift ..).mp hz)
    have v := (sat_and (ext y (ext z ρ)) cut found.lift).mp (h.1 recY)
    rw [sat_and, sat_lift]
    exact ⟨moveCut ρ z y v.1,(sat_lift ..).mp v.2⟩
  · intro hn
    have off : ¬ sat (ext z ρ) q.record :=
      fun hz => hn ((sat_lift (ext z ρ) (rootLabel M) q.record).mpr hz)
    exact moveOutside ρ z y off (h.2 (fun hz => off ((sat_lift ..).mp hz)))

theorem emptyRoot (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext (rootLabel M) ρ)) edge := by
  intro h
  rw [edge, sat_and] at h
  have o : sat (ext y (ext (rootLabel M) ρ)) source.edge :=
    h.2 (fun hz => notRecord ρ ((sat_lift ..).mp hz))
  rw [G.UnitPA.Data.edge, sat, sat, source.apply_args] at o
  have ran := source.answer_domain ρ _ _ _ _ (o (notNumeric ρ y))
  obtain ⟨p,hp,_⟩ := (source.range_spec ..).mp ran
  exact notPositive ρ p hp

/-- An alleged descending row through x must descend at β(0) too. -/
theorem upperAt (ρ : Fin 8 → M) (x : M) : sat (ext x ρ) a.upper := by
  change sat (ext x ρ) (Endpoint.Raw.well edge)
  simp only [Endpoint.Raw.well, sat, sat_ex, sat_and, binary 2, binary 3, binary 4]
  rintro ⟨z,hx,step⟩
  obtain ⟨y,_,hy⟩ := step (rootLabel M) (containsRoot ρ x z hx)
  exact emptyRoot ρ y hy

theorem upper (Γ : Context 8) : Proof Γ (.all a.upper) := by
  apply I.consequence
  intro N ops pa ρ _ x
  exact upperAt ρ x

/-- Retain the original label as the existential witness. The
biconditional is tested on every candidate, including nonstandard ones. -/
theorem slice (Γ : Context 8) : Proof Γ a.slice := by
  apply I.consequence
  intro N ops pa ρ _
  change sat ρ (.all (.ex (.all (.iff (two 3 a.edge 0 1)
    (.and (two 3 a.edge 0 2) (one 3 a.upper 0))))))
  simp only [sat, sat_ex, sat_iff, sat_and, binary 3, unary]
  intro z
  exact ⟨z,fun y => ⟨fun h => ⟨h,upperAt ρ y⟩,And.left⟩⟩

theorem trim : a.Trim (r.qualified q) := slice (r.qualified q)

end LTF.LG2
