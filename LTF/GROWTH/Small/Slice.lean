import LTF.GROWTH.Small.Link

/-! Cut a path into the first, middle and final sections, retaining
the connection between the actual values at the cuts. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {C} {A : M → M} {K : M} {R : M → M → Prop}

theorem Trail.finish (h : Trail R (num 1) x y) : R x y := by
  obtain ⟨F,_,a,b,e⟩ := h.stream
  have r := e _ zero_lt_one
  rwa [a,← numeral 0,b] at r

theorem Trail.empty (h : Trail R (num 0) x y) : x = y := by
  obtain ⟨_,_,_,_,a,b,_⟩ := h
  exact a.unique b

theorem Trail.front (h : Trail R (S n) x y) (d : Definable₂ R) :
    ∃ u, R x u ∧ Trail R n u y := by
  have e : S n = add (num 1) n := by rw [add_comm,S]
  rw [e] at h
  obtain ⟨u,f,g⟩ := h.split d
  exact ⟨u,f.finish,g⟩

theorem Trail.back (h : Trail R (S n) x y) (d : Definable₂ R) :
    ∃ u, Trail R n x u ∧ R u y := by
  change Trail R (add n (num 1)) x y at h
  obtain ⟨u,f,g⟩ := h.split d
  exact ⟨u,f,g.finish⟩

theorem Link.mono (h : Link C A r x y) : le x y := by
  obtain ⟨p,a,_,e⟩ := h
  rw [← e]
  exact C.table.act_ge p a

theorem trailLe (h : Trail (Link C A r) n x y) : le x y :=
  h.fold (Q := fun _ z => le x z) (by unfold le; definable) (le_refl _)
    (fun _ _ _ _ m e => le_trans m e.mono)

theorem idLe (C : Spec s c) (x : M) : le (J C (num 0) x) x := by
  by_cases h : lt x s
  · exact .inr (C.table.atZero (le_of_lt h))
  exact le_trans (C.table.action_bound ..) (le_of_not_lt h)

theorem Spine.slice (g : Spine C r K A) (h : Trail (Link C A r) (S n) x y)
    (p : le j n) :
    ∃ u v, Link C A r x u ∧ Trail (Link C A r) j u v ∧ le v y := by
  obtain ⟨u,f,t⟩ := h.front g.linkDef
  obtain ⟨v,l,_,b⟩ := t.trim g.linkDef p
  exact ⟨u,v,f,l,trailLe b⟩

#print axioms Spine.slice
end LTF.GROWTH.Small
