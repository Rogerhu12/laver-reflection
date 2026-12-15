import LTF.TOP2.BranchTwo
import LTF.TOP3.Critical

/-!
# Duplicate naturals exclude an ordinal above the internal omega

Any transitive object of height at most two with a distinct copy
must contain the singleton of zero. Otherwise both copies lie in the
first two powers, where extensionality holds. It follows that both
are successors of one, and both belong to every inductive object.
They cannot occur together in an ordinal.
-/
namespace LTF.TOP2.Branch.Shadow
open LTF.B.ArithGraph (InOmega)
open FirstTwo (Initial)
variable {α : Type} {r : α → α → Prop} {e a t l x b : α}

theorem bothSuccessors (powers : Initial r e a t)
    (ne : x ≠ b) (same : ∀ y, r y x ↔ r y b)
    (small : ∀ y z q, r y b → r z y → ¬ r q z) (closed : G.Closed r b) :
    B.IsSucc r a x ∧ B.IsSucc r a b := by
  have below (y) (h : r y b) : r y t :=
    powers.cover y (fun z hz q => small y z q h hz)
  have contains : r a b := by
    apply Classical.byContradiction
    intro out
    have short : FirstTwo.Short r b := by
      intro y hy
      rcases (powers.two y).mp (below y hy) with eq|eq
      · rw [eq]
        exact powers.empty
      exact (out (eq ▸ hy)).elim
    have copy : FirstTwo.Short r x := fun y h => short y ((same y).mp h)
    exact ne (powers.ext x b (powers.cover x copy) (powers.cover b short) same)
  have successor : B.IsSucc r a b := by
    intro y
    refine ⟨fun h => ?_,fun h => h.elim (closed a contains y) (fun eq => eq.symm ▸ contains)⟩
    exact ((powers.two y).mp (below y h)).imp (powers.one y).mpr id
  exact ⟨fun y => (same y).trans (successor y),successor⟩

theorem naturalTwo (powers : Initial r e a t) (step : B.IsSucc r a x) :
    InOmega r x := by
  have one : B.IsSucc r e a := by
    intro y
    exact (powers.one y).trans ⟨Or.inr,fun h => h.elim (fun m => (powers.empty y m).elim) id⟩
  apply (TOP3.Critical.natural x).mpr
  intro D zero succ
  exact succ a (succ e (zero e powers.empty) a one) x step

theorem noAbove
    (dup : ∃ u b, u ≠ b ∧ (∀ y, r y u ↔ r y b) ∧
      (∀ y z q, r y b → r z y → ¬ r q z) ∧ G.Closed r b)
    (powers : Initial r e a t) (lim : G.Limit r l)
    (above : ∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) : False := by
  obtain ⟨u,b,ne,same,small,closed⟩ := dup
  obtain ⟨w,wl,omega⟩ := above
  obtain ⟨left,right⟩ := bothSuccessors powers ne same small closed
  have ul := lim.1.1 w wl u ((omega u).mpr (naturalTwo powers left))
  have bl := lim.1.1 w wl b ((omega b).mpr (naturalTwo powers right))
  rcases lim.1.2.2 u b ul bl with eq|ub|bu
  · exact ne eq
  · have uu := (same u).mpr ub
    exact small u u u ub uu uu
  have bb := (same b).mp bu
  exact small b b b bb bb bb

#print axioms bothSuccessors
#print axioms naturalTwo
#print axioms noAbove
end LTF.TOP2.Branch.Shadow
