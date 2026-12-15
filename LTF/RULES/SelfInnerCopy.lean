import LTF.RULES.SelfInnerMerge

/-! Assignment recoding for the corrected binder-body forcing. -/
namespace LTF.RULES.SelfInner
open Laver.Arith
open LTF.A.Model LTF.H6
open Tower (selector names)
open Choice (Next chart atomT changeF)
open Diagonal (atom)
open Assignment (Change)
open Copy (Same Image copyAt equivalent smaller avoid permit moveNext ask)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {D : M → Prop} {v e q b p s r t i y x a u w : M}

theorem copyForces {P : Prop} (pos : Image v e q p r) (neg : Image v e q s t)
    (step : Copy.Row v e q a u w) (g : Forces p s a w P) : Forces r t a u P := by
  intro z h
  apply g z
  refine ⟨⟨h.1.1,?_⟩,h.2⟩
  intro c hc
  have k : Copy.Row v e q c u w := by
    rcases lt_succ.mp hc with l | eq
    · exact smaller step l
    · exact eq.symm ▸ step
  exact ⟨fun hit => (h.1.2 c hc).1 ((copyAt pos k).mpr hit),
    fun hit => (h.1.2 c hc).2 ((copyAt neg k).mpr hit)⟩

theorem recode (sm : lt v e) (h : Same e v)
    (f : Mask D (chart selector) (Copy.budget e q b) p s)
    (pos : Image v e q p r) (neg : Image v e q s t) :
    Mask D (chart selector) b r t := by
  intro a u hit
  have src : ∃ w, Copy.Row v e q a u w ∧ (mark p a w ∨ mark s a w) := by
    rcases hit with l | k
    · obtain ⟨w,step,m⟩ := Copy.source pos l
      exact ⟨w,step,.inl m⟩
    · obtain ⟨w,step,m⟩ := Copy.source neg k
      exact ⟨w,step,.inr m⟩
  obtain ⟨w,step,old⟩ := src
  have hw := equivalent h step
  have yes := copyAt pos step
  have no := copyAt neg step
  obtain ⟨leaf,atomOld,bind⟩ := f a w old
  refine ⟨leaf,?_,?_⟩
  · intro j k x z hx hz
    have g := atomOld j k x z ((hw j x).mp hx) ((hw k z).mp hz)
    constructor
    · intro eq
      exact ⟨fun m => (g.1 eq).1 (yes.mp m),fun m => (g.1 eq).2 (no.mp m)⟩
    · intro eq
      exact ⟨fun m => (g.2 eq).1 (yes.mp m),fun m => (g.2 eq).2 (no.mp m)⟩
  · intro i y eq
    subst a
    constructor
    · intro m x hx dx
      obtain ⟨d,k,g⟩ := (bind i y rfl).1 (yes.mp m) x (ask step hx) dx
      have child : Copy.Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨d,moveNext hw k,copyForces pos neg child g⟩
    · intro m
      obtain ⟨x,dx,sel,d,k,g⟩ := (bind i y rfl).2 (no.mp m)
      have child : Copy.Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨x,dx,permit sm h step sel,d,moveNext hw k,copyForces pos neg child g⟩

theorem enlarge {P : Prop} (sm : le v e) (h : Same e v)
    (k : ∀ b, ∃ p s, Mask D (chart selector) b p s ∧ Forces p s q v P) :
    ∀ b, ∃ p s, Mask D (chart selector) b p s ∧ Forces p s q e P := by
  rcases sm with l|eq
  · intro b
    obtain ⟨p,s,f,g⟩ := k (Copy.budget e q b)
    obtain ⟨r,pos⟩ := Copy.copy v e q p
    obtain ⟨t,neg⟩ := Copy.copy v e q s
    have start : Copy.Row v e q q e v := .inr ⟨rfl,rfl,le_refl _⟩
    exact ⟨r,t,recode l h f pos neg,copyForces pos neg start g⟩
  · exact eq ▸ k


#print axioms copyForces
#print axioms recode
#print axioms enlarge
end LTF.RULES.SelfInner
