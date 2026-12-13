import LTF.LA6.Defs

/-! An existential block needs a positive equality already in the
localization of its first natural-number test. Follow just that branch
of a single sparse diagram, without choosing witnesses uniformly in the
cutoff or the trial. -/
namespace LTF.LA6
open Laver.Arith
open LaverReflection (slot each someF arr eqn no both eitherF iffF)
open LTF.A.Model
open LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 2048
set_option maxHeartbeats 240000
set_option pp.proofs false
variable {M : Type} [Ops M]

private structure Diagram (p s : M) : Prop where
  neq : ∀ i j e, mark p (bin 0 i j) e → ¬ mark s (bin 0 i j) e
  neg : ∀ x e, mark p (un 2 x) e →
    mark p x e ∧ (mark s (un 2 x) e ↔ ¬ mark s x e)
  imp : ∀ x y e, mark p (bin 3 x y) e →
    mark p x e ∧ mark p y e ∧ (mark s (bin 3 x y) e ↔ (mark s x e → mark s y e))
  counter : ∀ i y e, mark p (bin 4 i y) e → ¬ mark s (bin 4 i y) e →
    ∃ v, mark p y v ∧ ¬ mark s y v

private theorem Diagram.left {p s x y e : M} (h : Diagram p s)
    (a : mark p (conj x y) e) (b : mark s (conj x y) e) :
    mark p x e ∧ mark s x e := by
  obtain ⟨m,n⟩ := h.neg _ _ a
  obtain ⟨l,_,r⟩ := h.imp _ _ _ m
  refine ⟨l,Classical.byContradiction fun bad => ?_⟩
  exact n.mp b (r.mpr fun hx => (bad hx).elim)

private theorem Diagram.witness {p s i x e : M} (h : Diagram p s)
    (a : mark p (existsAt i x) e) (b : mark s (existsAt i x) e) :
    ∃ v, mark p x v ∧ mark s x v := by
  obtain ⟨m,n⟩ := h.neg _ _ a
  obtain ⟨v,q,r⟩ := h.counter _ _ _ m (n.mp b)
  obtain ⟨u,t⟩ := h.neg _ _ q
  exact ⟨v,u,Classical.byContradiction fun bad => r (t.mpr bad)⟩

private theorem Diagram.exclude {p s : M} (h : Diagram p s) (d u e : M)
    (a : mark p (wrapper d u) e) (b : mark s (wrapper d u) e) : False := by
  obtain ⟨v,q,r⟩ := h.witness a b
  obtain ⟨g,j⟩ := h.left q r
  obtain ⟨w,t,l⟩ := h.witness g j
  obtain ⟨f,k⟩ := h.left t l
  exact h.neq _ _ _ f k

private theorem chooseValue (e i : M) :
    ∃ x, ¬ Gets e i x → (¬ ∃ z, Gets e i z) ∧ x = num 1 := by
  by_cases h : ∃ x, Gets e i x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,fun g => (g hx).elim⟩
  · exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

variable [IsPA M]

private theorem eqImpossible (ρ : Fin 18 → M) (f : Signs.Frame)
    (ns : ∀ σ : Fin 10 → M, ¬ sat σ (Raw.sim Signs.interior))
    (a : sat ρ (Signs.atomic (Signs.quotient f Signs.interior)
      (slot 15) (slot 16) (slot 17) 18))
    (i j : M) (eq : ρ 1 = bin 0 i j) : ¬ mark (ρ 2) (ρ 1) (ρ 0) := by
  obtain ⟨x,hx⟩ := chooseValue (ρ 0) i
  obtain ⟨y,hy⟩ := chooseValue (ρ 0) j
  simp only [Signs.atomic, each, arr, Signs.value, eitherF, no, both, someF, Signs.get,
    eqn, iffF, Signs.hit, sat_read, signAt, sat_and, sat_iff, sat_ex, sat] at a
  intro yes
  have same := ((a i j x y hx hy).1 eq).mp yes
  change sat (ext y (ext x (ext j (ext i ρ))))
    (Signs.binary f (Raw.sim Signs.interior) (slot 20) (slot 21) 22) at same
  rw [Signs.binary,sat_sub] at same
  exact ns _ same

private theorem propAt (ρ : Fin 18 → M)
    (h : sat ρ (Signs.propositional (slot 14) (slot 15) (slot 16) (slot 17) 18)) :
    (∀ x, ρ 1 = un 2 x → mark (ρ 3) x (ρ 0) ∧
      (mark (ρ 2) (ρ 1) (ρ 0) ↔ ¬ mark (ρ 2) x (ρ 0))) ∧
    (∀ x y, ρ 1 = bin 3 x y → mark (ρ 3) x (ρ 0) ∧ mark (ρ 3) y (ρ 0) ∧
      (mark (ρ 2) (ρ 1) (ρ 0) ↔ (mark (ρ 2) x (ρ 0) → mark (ρ 2) y (ρ 0)))) := by
  simp only [Signs.propositional, each, arr, eqn, both, iffF, no, Signs.hit,
    signAt, sat_and, sat_iff, sat] at h
  exact ⟨fun x => (h x).1,fun x => (h x).2⟩

private theorem counterAt (ρ : Fin 18 → M) (w : Signs.World)
    (h : sat ρ (Signs.binder w (slot 13) (slot 14) (slot 15) (slot 16) (slot 17) 18))
    (i y : M) (eq : ρ 1 = bin 4 i y) (bad : ¬ mark (ρ 2) (ρ 1) (ρ 0)) :
    ∃ v, mark (ρ 3) y v ∧ ¬ mark (ρ 2) y v := by
  simp only [Signs.binder, each, arr, eqn, both, no, someF, Signs.hit,
    signAt, sat_and, sat_ex, sat] at h
  obtain ⟨_,_,v,_,q⟩ := (h i y eq).2 bad
  exact ⟨v,q⟩

/-- The negative universal in the existential necessarily visits its
counterexample, even at challenge bound zero. -/
theorem noPositive (ρ : Fin 13 → M) (f : Signs.Frame) (d u : M)
    (hp : ρ 2 = wrapper d u)
    (ns : ∀ σ : Fin 10 → M, ¬ sat σ (Raw.sim Signs.interior)) :
    ¬ sat ρ (Signs.positive (Signs.quotient f Signs.interior) (slot 10) (slot 12) 13) := by
  intro h
  simp only [Signs.positive, each, someF, arr, both, Signs.hit, signAt, sat_and,
    sat_ex, sat] at h
  let b : M := num 0
  obtain ⟨p,s,seen,yes,rules⟩ := h b
  let τ (c v : M) := ext v (ext c (ext s (ext p (ext b ρ))))
  have table : Diagram p s := by
    constructor
    · intro i j e he
      exact eqImpossible (τ (bin 0 i j) e) f ns (rules _ e he).1 i j rfl
    · intro x e he
      exact (propAt (τ (un 2 x) e) (rules _ e he).2.1).1 x rfl
    · intro x y e he
      exact (propAt (τ (bin 3 x y) e) (rules _ e he).2.1).2 x y rfl
    · intro i y e he bad
      exact counterAt (τ (bin 4 i y) e) (Signs.quotient f Signs.interior)
        (rules _ e he).2.2 i y rfl bad
  change mark p (ρ 2) (ρ 0) at seen
  change mark s (ρ 2) (ρ 0) at yes
  rw [hp] at seen yes
  exact table.exclude d u (ρ 0) seen yes

end LTF.LA6
