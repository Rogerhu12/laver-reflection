import LTF.TOP2.InterfacePullback
import LTF.G.Transfer

/-!
# Raw separation on a padded presentation

All edges of the chosen component stay in the component in both
directions. Its complement has no well-founded names. Parameters of
a raw separation test may nevertheless lie in that complement.

Within a translated formula, a variable is either a component variable
or a fixed outside name. Atoms comparing the two components are false.
Atoms on two outside parameters are constant. Each quantified value is
in the chosen component because its quantifier is guarded by W.
-/
namespace LTF.TOP2.Interface.Padding
open LTF.G (Var Pure W Sim RepresentsMem)
open LTF.B.Fm (Holds setAt)
variable {α β Γ : Type} {r : α → α → Prop} {s : β → β → Prop}
  {i : α → β}

def Inside (i : α → β) (b : β) := ∃ x, i x = b

structure Component (r : α → α → Prop) (s : β → β → Prop) (i : α → β)
    : Prop extends G.Initial r s i where
  up : ∀ x b, s (i x) b → Inside i b
  covers : ∀ b, W s b → Inside i b

namespace Component
variable (C : Component r s i)
include C

theorem connected {x y : β} (e : s x y) : Inside i x ↔ Inside i y := by
  constructor
  · rintro ⟨a,rfl⟩
    exact C.up a y e
  · rintro ⟨b,rfl⟩
    exact C.down b x e

theorem well (x : α) : W s (i x) ↔ W r x := by
  constructor
  · rintro h ⟨t,xt,fall⟩
    apply h
    refine ⟨i t,(C.edge _ _).mp xt,?_⟩
    intro v hv
    obtain ⟨a,rfl⟩ := C.down t v hv
    obtain ⟨b,bt,ba⟩ := fall a ((C.edge _ _).mpr hv)
    exact ⟨i b,(C.edge _ _).mp bt,(C.edge _ _).mp ba⟩
  · rintro h ⟨t,xt,fall⟩
    obtain ⟨a,rfl⟩ := C.up x t xt
    apply h
    refine ⟨a,(C.edge _ _).mpr xt,?_⟩
    intro v hv
    obtain ⟨w,wa,wv⟩ := fall (i v) ((C.edge _ _).mp hv)
    obtain ⟨u,rfl⟩ := C.down a w wa
    exact ⟨u,(C.edge _ _).mpr wa,(C.edge _ _).mpr wv⟩

theorem read {q : β} {x y : β} (h : G.Reads s q x y) :
    (Inside i x ↔ Inside i q) ∧ (Inside i y ↔ Inside i q) := by
  obtain ⟨p,pq,_,v,_,pair,both⟩ := h
  have vq := (C.connected ((both v).mpr (.inr rfl))).trans (C.connected pq)
  exact ⟨(C.connected ((pair x).mpr (.inl rfl))).trans vq,
    (C.connected ((pair y).mpr (.inr rfl))).trans vq⟩

private theorem restrict {q x y : α} (h : G.Reads s (i q) (i x) (i y)) :
    G.Reads r q x y := by
  obtain ⟨p,pq,pp⟩ := h
  obtain ⟨u,rfl⟩ := C.down q p pq
  obtain ⟨a,b,hx,hy,o⟩ := C.toInitial.pair_down pp
  have ex := C.inject _ _ hx
  have ey := C.inject _ _ hy
  subst a
  subst b
  exact ⟨u,(C.edge _ _).mpr pq,o⟩

theorem similar (x y : α) : Sim s (i x) (i y) ↔ Sim r x y := by
  refine ⟨?_,fun h => C.toInitial.sim_up h⟩
  rintro ⟨q,bis,h⟩
  obtain ⟨t,rfl⟩ := (C.read h).1.mp ⟨x,rfl⟩
  refine ⟨t,?_,C.restrict h⟩
  intro a b e
  have m := bis _ _ (C.toInitial.read_up e)
  constructor
  · intro u ua
    obtain ⟨v,vb,g⟩ := m.1 (i u) ((C.edge _ _).mp ua)
    obtain ⟨w,rfl⟩ := C.down b v vb
    exact ⟨w,(C.edge _ _).mpr vb,C.restrict g⟩
  · intro v vb
    obtain ⟨u,ua,g⟩ := m.2 (i v) ((C.edge _ _).mp vb)
    obtain ⟨w,rfl⟩ := C.down a u ua
    exact ⟨w,(C.edge _ _).mpr ua,C.restrict g⟩

theorem member (x y : α) : RepresentsMem s (i x) (i y) ↔ RepresentsMem r x y := by
  constructor
  · rintro ⟨z,e,h⟩
    obtain ⟨a,rfl⟩ := C.down y z e
    exact ⟨a,(C.edge _ _).mpr e,(C.similar _ _).mp h⟩
  · rintro ⟨z,e,h⟩
    exact ⟨i z,(C.edge _ _).mp e,(C.similar _ _).mpr h⟩

theorem simInside {x y : β} (h : Sim s x y) : Inside i x ↔ Inside i y := by
  obtain ⟨_,_,e⟩ := h
  exact (C.read e).1.trans (C.read e).2.symm

theorem memInside {x y : β} (h : RepresentsMem s x y) : Inside i x ↔ Inside i y := by
  obtain ⟨_,e,g⟩ := h
  exact (C.simInside g).symm.trans (C.connected e)

end Component

private def Argument (i : α → β) (x : Γ → β) :=
  (∃ v : Γ → α, Var id v ∧ x = fun z => i (v z)) ∨
  ∃ b, ¬ Inside i b ∧ x = fun _ => b

private theorem fixed (i : α → β) (b : β) : Argument i (fun _ : Γ => b) := by
  by_cases h : Inside i b
  · obtain ⟨x,rfl⟩ := h
    exact .inl ⟨fun _ => x,.param x,rfl⟩
  · exact .inr ⟨b,h,rfl⟩

private theorem weaken {x : Γ → β} (h : Argument i x) :
    Argument i (fun z : α × Γ => x z.2) := by
  rcases h with ⟨v,hv,rfl⟩ | ⟨b,hb,rfl⟩
  · exact .inl ⟨fun z => v z.2,.wk hv,rfl⟩
  · exact .inr ⟨b,hb,rfl⟩

private theorem congruent {P Q : Γ → Prop} (h : ∀ z, Q z ↔ P z) (p : Pure r id P) :
    Pure r id Q := by
  have e : Q = P := funext fun z => propext (h z)
  exact e.symm ▸ p

private theorem truth (P : Prop) : Pure r id (fun _ : Γ => P) := by
  have t : Pure r id (fun _ : Γ => ∀ u : α, u = u) := .all (.eq .top .top)
  by_cases h : P
  · exact congruent (P := fun _ : Γ => ∀ u : α, u = u)
      (fun _ => ⟨fun _ _ => rfl,fun _ => h⟩) t
  · exact congruent (P := fun _ : Γ => ¬ ∀ u : α, u = u)
      (fun _ => ⟨fun p _ => h p,fun n => (n (fun _ => rfl)).elim⟩) (Pure.neg t)

private theorem pureAtom {T : β → β → Prop} {U : α → α → Prop}
    (cross : ∀ {x y}, T x y → (Inside i x ↔ Inside i y))
    (agree : ∀ x y, T (i x) (i y) ↔ U x y)
    (atom : ∀ {v w : Γ → α}, Var id v → Var id w → Pure r id (fun z => U (v z) (w z)))
    {x y : Γ → β} (hx : Argument i x) (hy : Argument i y) :
    Pure r id (fun z => T (x z) (y z)) := by
  rcases hx with ⟨v,hv,rfl⟩ | ⟨b,hb,rfl⟩ <;>
    rcases hy with ⟨w,hw,rfl⟩ | ⟨c,hc,rfl⟩
  · exact congruent (fun z => agree (v z) (w z)) (atom hv hw)
  · refine congruent (P := fun _ => False) ?_ (truth False)
    exact fun z => ⟨fun h => hc ((cross h).mp ⟨v z,rfl⟩),False.elim⟩
  · refine congruent (P := fun _ => False) ?_ (truth False)
    exact fun z => ⟨fun h => hb ((cross h).mpr ⟨w z,rfl⟩),False.elim⟩
  · exact truth (T b c)

namespace Component
variable (C : Component r s i)
include C

private theorem raw (p : B.Fm) (v : Γ → Nat → β)
    (hv : ∀ j, Argument i (fun z => v z j)) :
    Pure r id (fun z => Quotient.raw s (v z) p) := by
  induction p generalizing Γ with
  | eq x y =>
    exact pureAtom (T := Sim s) (U := Sim r) C.simInside C.similar
      (fun a b => Pure.sim a b) (hv x) (hv y)
  | mem x y =>
    exact pureAtom (T := RepresentsMem s) (U := RepresentsMem r) C.memInside C.member
      (fun a b => Quotient.pureMem a b) (hv x) (hv y)
  | neg p ih => exact .neg (ih v hv)
  | imp p q ih jh => exact .imp (ih v hv) (jh v hv)
  | all k p ih =>
    let w := fun z : α × Γ => setAt (v z.2) k (i z.1)
    have hw (j : Nat) : Argument i (fun z => w z j) := by
      by_cases e : j = k
      · simp only [w,setAt,ite_eq_left e]
        exact .inl ⟨Prod.fst,.top,rfl⟩
      · simp only [w,setAt,ite_eq_right e]
        exact weaken (hv j)
    refine congruent (P := fun z => ∀ u : α, W r u → Quotient.raw s (w (u,z)) p)
      ?_ (.all (.imp (Quotient.pureW .top) (ih w hw)))
    intro z
    constructor
    · exact fun h u hu => h (i u) ((C.well u).mpr hu)
    · intro h b hb
      obtain ⟨u,rfl⟩ := C.covers b hb
      exact h u ((C.well u).mp hb)

private theorem matrix (p : B.Fm) (σ : Nat → β) :
    Pure r id (fun z => Holds s (setAt σ 0 (i z)) (Quotient.matrix p).body) := by
  let f := fun j => (Quotient.Compile.slot (B.ZFHelpers.span p) j).val
  let v := fun z : α => fun j => setAt σ 0 (i z) (f j)
  have hv (j : Nat) : Argument i (fun z => v z j) := by
    by_cases e : f j = 0
    · simp only [v,setAt,ite_eq_left e]
      exact .inl ⟨id,.root,rfl⟩
    · simp only [v,setAt,ite_eq_right e]
      exact fixed i _
  refine congruent (P := fun z => W r z ∧ Quotient.raw s (v z) p) ?_
    (.both (Quotient.pureW .root) (C.raw p v hv))
  intro z
  rw [Quotient.matrix,B.ArithGraph.holds_conj,Quotient.Code.holds_good,
    Quotient.Code.holds_formula]
  exact and_congr (C.well z) Iff.rfl

/-- Arbitrary external parameters are allowed, including non-typed
parameters and parameters outside the component. -/
theorem separation (seed : α) (cut : G.Comprehension r)
    (p q : B.Fm) (shape : q = (Quotient.matrix p).body) :
    B.Valid s (B.ZAx.sep q).form := by
  apply Quotient.rawValidOfSlices q
  intro σ b
  by_cases h : Inside i b
  · obtain ⟨a,rfl⟩ := h
    have pure : Pure r id (fun z => Holds s (setAt σ 0 (i z)) q) := by
      rw [shape]
      exact C.matrix p σ
    obtain ⟨d,row⟩ := cut _ pure a
    refine ⟨i d,fun x => ?_⟩
    by_cases g : Inside i x
    · obtain ⟨z,rfl⟩ := g
      change s (i z) (i d) ↔ s (i z) (i a) ∧ Holds s (setAt σ 0 (i z)) q
      rw [← C.edge,← C.edge]
      exact row z
    · exact ⟨fun e => (g (C.down d x e)).elim,fun e => (g (C.down a x e.1)).elim⟩
  · obtain ⟨d,row⟩ := cut (fun _ => False) (truth False) seed
    refine ⟨i d,fun x => ?_⟩
    constructor
    · intro e
      obtain ⟨u,rfl⟩ := C.down d x e
      exact ((row u).mp ((C.edge _ _).mpr e)).2.elim
    · rintro ⟨e,m⟩
      rw [shape,Quotient.matrix,B.ArithGraph.holds_conj,Quotient.Code.holds_good] at m
      have good : W s x := m.1
      exact (h ((C.connected e).mp (C.covers x good))).elim

theorem seven (seed : α) (cut : G.Comprehension r) :
    ∀ q ∈ Pullback.matrices, B.Valid s (B.ZAx.sep q).form := by
  intro q listed
  unfold Pullback.matrices at listed
  obtain ⟨p,_,h⟩ := List.mem_map.mp listed
  exact C.separation seed cut p q h.symm

end Component

open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (edge env)
variable {a : I.Levels} {Δ : Context 14}

/-- At each assignment to the six original names, only the chosen
component is required to support comprehension. -/
def Presented (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (α : Type) (r : α → α → Prop) (i : α → M),
      Component r (edge a (env 6 σ)) i ∧ Nonempty α ∧ G.Comprehension r

private theorem proveList (z : B.Fm → B.ZAx) (tests : List B.Fm)
    (valid : ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
      ∀ q ∈ tests, B.Valid (edge a (env 6 σ)) (z q).form) :
    ∀ q ∈ tests, Proof Δ (RawPA.test a (z q).form) := by
  intro q hq
  apply I.consequence
  intro M _ _ σ ctx
  exact (RawPA.holds_axiom (a := a) σ (z q)).mpr (valid M σ ctx q hq)

theorem seven (present : Presented a Δ) : Pullback.Seven a Δ := by
  refine proveList (a := a) (Δ := Δ) B.ZAx.sep Pullback.matrices ?_
  intro M _ _ σ ctx
  obtain ⟨A,r,i,C,⟨seed⟩,cut⟩ := present M σ ctx
  exact C.seven seed cut

#print axioms Component.well
#print axioms Component.similar
#print axioms Component.separation
#print axioms Component.seven
#print axioms seven
end LTF.TOP2.Interface.Padding
