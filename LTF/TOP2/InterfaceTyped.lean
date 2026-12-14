import LTF.TOP2.Interface
import LTF.H6.Adjacent

/-!
# Reading the common representation on its typed labels

Take the quotient by the supplied similarity test on upper labels.
Mirror, composition, reflexivity on upper labels and the existing
invariance sequent suffice to construct the reading. No assumption
on an edge outside the upper domain enters the construction.

For this reading the entire table input is equivalent to seven PA
separation sequents in the context of the same six witnesses.
The limit and rank sequents are used afterwards by the table proof.
-/
namespace LTF.TOP2.Interface.Typed
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (un rel env atUn atRel pop)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index)
variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
variable {Γ : Context 8} {Δ : Context 14}

def upper (a : I.Levels) (ρ : Fin 8 → M) (x : M) := sat (ext x ρ) a.upper
def same (a : I.Levels) (ρ : Fin 8 → M) (x y : M) := sat (ext x (ext y ρ)) a.sim

def member (a : I.Levels) (ρ : Fin 8 → M) (v t : M) :=
  ∃ w, Rows.edge a ρ w t ∧ upper a ρ w ∧ same a ρ w v

/-- All laws are restricted to the original upper domain. -/
structure Laws (a : I.Levels) (ρ : Fin 8 → M) : Prop where
  refl : ∀ t, upper a ρ t → same a ρ t t
  symm : ∀ t, upper a ρ t → ∀ u, upper a ρ u → same a ρ t u → same a ρ u t
  trans : ∀ t, upper a ρ t → ∀ u, upper a ρ u → ∀ v, upper a ρ v →
    same a ρ t u → same a ρ u v → same a ρ t v
  inv : ∀ t, upper a ρ t → ∀ u v, upper a ρ u → same a ρ t u → upper a ρ v →
    (member a ρ v u ↔ member a ρ v t)

namespace Laws
variable (C : Laws a ρ)

def labels : Setoid {d : M // upper a ρ d} where
  r x y := same a ρ x.val y.val
  iseqv := ⟨fun x => C.refl _ x.property,
    fun {x y} => C.symm _ x.property _ y.property,
    fun {x y z} => C.trans _ x.property _ y.property _ z.property⟩

abbrev World := _root_.Quotient C.labels

def link (d : M) (X : C.World) :=
  ∃ h : upper a ρ d, _root_.Quotient.mk C.labels ⟨d,h⟩ = X

def mem (X Y : C.World) :=
  ∃ w b, C.link w X ∧ C.link b Y ∧ Rows.edge a ρ w b

theorem same_iff {d b : M} {X Y : C.World} (hd : C.link d X) (hb : C.link b Y) :
    same a ρ d b ↔ X = Y := by
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨v,rfl⟩ := hb
  exact ⟨fun h => _root_.Quotient.sound h, fun h => _root_.Quotient.exact h⟩

theorem domain {d : M} {X : C.World} (h : C.link d X) : upper a ρ d := by
  obtain ⟨u,_⟩ := h
  exact u

/-- The invariant allows the member to have a different name when
the parent label changes. -/
theorem mem_iff {d b : M} {X Y : C.World} (hd : C.link d X) (hb : C.link b Y) :
    (∃ w, Rows.edge a ρ w b ∧ C.link w X) ↔ C.mem X Y := by
  constructor
  · rintro ⟨w,edge,hw⟩
    exact ⟨w,b,hw,hb,edge⟩
  · rintro ⟨w,c,hw,hc,edge⟩
    have bc := (C.same_iff hb hc).mpr rfl
    have wd := (C.same_iff hw hd).mpr rfl
    obtain ⟨v,ev,hv,vd⟩ :=
      (C.inv b (C.domain hb) c d (C.domain hc) bc (C.domain hd)).mp ⟨w,edge,C.domain hw,wd⟩
    have name : C.link v (_root_.Quotient.mk C.labels ⟨v,hv⟩) := ⟨hv,rfl⟩
    exact ⟨v,ev,hv,(C.same_iff name hd).mp vd⟩

def reading : Reading a ρ C.mem where
  link := C.link
  typed d := by
    constructor
    · intro h
      exact ⟨_,h,rfl⟩
    · rintro ⟨X,h,_⟩
      exact h
  onto X := by
    refine _root_.Quotient.inductionOn X ?_
    intro d
    exact ⟨d.val,d.property,rfl⟩
  same := by
    intro d b X Y hd hb
    exact C.same_iff hd hb
  mem := by
    intro d b X Y hd hb
    exact C.mem_iff hd hb
end Laws

/-- Reflexivity is needed only at upper names. -/
def reflexive (a : I.Levels) : Form 8 :=
  .all (.imp (un 1 a.upper 0) (rel 1 a.sim 0 0))

/-- Mirror and composition are R06 and R07. The invariant follows
from R05 through R08 by Rows.inv. -/
structure Proofs (a : I.Levels) (Γ : Context 8) : Prop where
  refl : Proof Γ (reflexive a)
  mirror : Proof Γ (Rows.mirror a)
  compose : Proof Γ (Rows.compose a)
  invariant : a.Invariant Γ

theorem Proofs.laws [IsPA M] (H : Proofs a Γ) (ctx : SatCtx ρ Γ) :
    Laws a ρ := by
  have re := soundCtx H.refl ρ ctx
  have mi := soundCtx H.mirror ρ ctx
  have co := soundCtx H.compose ρ ctx
  have iv := soundCtx H.invariant ρ ctx
  let m := fun j : Fin 12 => Form.ex (.and (rel 4 a.edge 0 j)
    (.and (un 4 a.upper 0) (rel 4 a.sim 0 1)))
  change sat ρ (.all (.imp (un 1 a.upper 0) (.all (.all
    (.imp (un 3 a.upper 1) (.imp (rel 3 a.sim 2 1) (.imp (un 3 a.upper 0)
      (.iff (m 2) (m 3))))))))) at iv
  simp only [m,reflexive,Rows.mirror,Rows.compose,sat,sat_iff,sat_and,sat_ex,
    atUn 1,atUn 2,atUn 3,atUn 4,atRel 1,atRel 2,atRel 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3] at re mi co iv
  exact ⟨re,mi,co,iv⟩

/-- The named H6 interpretation satisfies all four laws at every
height term. Its separate rank obstruction remains in force. -/
theorem adjacent (t : Term 8) (Γ : Context 8) : Proofs (H6.adjacent t) Γ := by
  refine ⟨?_,?_,?_,H6.Adjacent.invariant t Γ⟩
  · apply I.consequence
    intro N _ _ σ _
    have re := soundCtx (H6.Adjacent.reflexive t) σ (by intro _ h; cases h)
    simp only [reflexive,sat,atUn 1,atRel 1,pop 0] at re ⊢
    exact fun x _ => re x
  · apply I.consequence
    intro N _ _ σ _
    simp only [Rows.mirror,sat,atRel 2,pop 1,pop 0]
    intro x _ y _ h
    exact ((H6.Adjacent.sim t σ x y).mp h).symm
  · apply I.consequence
    intro N _ _ σ _
    simp only [Rows.compose,sat,atRel 3,pop 2,pop 1,pop 0]
    intro x _ y _ z _ h k
    exact ((H6.Adjacent.sim t σ x y).mp h).trans ((H6.Adjacent.sim t σ y z).mp k)

/-- Keep the six original names and interpret each separation axiom
using precisely the equality and membership used by Top.part. -/
def test (a : I.Levels) (p : B.Fm) : Form 14 :=
  Top.interpret a 6 (index 6) p

def Seven (a : I.Levels) (Δ : Context 14) :=
  ∀ p ∈ tableMatrices, Proof Δ (test a (B.ZAx.sep p).form)

theorem testAt {α : Type} {r : α → α → Prop} (σ : Fin 14 → M)
    (R : Reading a (env 6 σ) r) (domain : sat σ (Top.domain a)) (z : B.ZAx) :
    sat σ (test a z.form) ↔ B.Valid r z.form := by
  obtain ⟨θ,names⟩ := Interface.labels σ R domain
  rw [test,R.interpret z.form σ (index 6) θ rfl names]
  constructor
  · intro h η
    apply (B.Fm.holds_congr z.form (s := θ) (t := η) ?_).mp h
    intro i hi
    rw [B.ZAx.closed] at hi
    contradiction
  · exact fun valid => valid θ

private theorem readList [IsPA M] (σ : Fin 14 → M) (ctx : SatCtx σ Δ)
    {α : Type} {r : α → α → Prop} (R : Reading a (env 6 σ) r)
    (domain : Proof Δ (Top.domain a)) (z : B.Fm → B.ZAx) (ps : List B.Fm)
    (proof : ∀ p ∈ ps, Proof Δ (test a (z p).form)) :
    ∀ p ∈ ps, B.Valid r (z p).form :=
  fun p hp => (testAt σ R (soundCtx domain σ ctx) (z p)).mp (soundCtx (proof p hp) σ ctx)

private theorem proveList (domain : Proof Δ (Top.domain a))
    (z : B.Fm → B.ZAx) (ps : List B.Fm)
    (input : ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N), SatCtx σ Δ →
      ∃ (α : Type) (r : α → α → Prop), Nonempty (Reading a (env 6 σ) r) ∧
        ∀ p ∈ ps, B.Valid r (z p).form) :
    ∀ p ∈ ps, Proof Δ (test a (z p).form) := by
  intro p hp
  apply I.consequence
  intro N _ _ σ ctx
  obtain ⟨α,r,⟨R⟩,valid⟩ := input N σ ctx
  exact (testAt σ R (soundCtx domain σ ctx) (z p)).mpr (valid p hp)

theorem sevenOfInput (domain : Proof Δ (Top.domain a)) (input : InputOfTests a Δ) :
    Seven a Δ :=
  proveList domain B.ZAx.sep tableMatrices input

private theorem raisedSat (j : Nat) (σ : Fin (8+j) → M)
    (ctx : SatCtx σ (Top.raised Γ j)) : SatCtx (env j σ) Γ := by
  induction j with
  | zero => exact ctx
  | succ j ih =>
    let τ : Fin (8+j) → M := fun i => σ i.succ
    have e : σ = ext (σ 0) τ := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i <;> rfl
    change SatCtx σ (raiseCtx (Top.raised Γ j)) at ctx
    rw [e] at ctx ⊢
    exact ih τ ((raise_iff _).mp ctx)

/-- The context used in Top.Construction after introducing P. -/
def context6 (a : I.Levels) (Γ : Context 8) (P : Form 14) : Context 14 :=
  P :: Top.raised (a.represented :: Γ) 6

variable {P : Form 14}

theorem inputOfSeven (H : Proofs a Γ)
    (domain : Proof (context6 a Γ P) (Top.domain a)) (tests : Seven a (context6 a Γ P)) :
    InputOfTests a (context6 a Γ P) := by
  intro N _ _ σ ctx
  have rest : SatCtx σ (Top.raised (a.represented :: Γ) 6) :=
    fun _ h => ctx _ (.tail _ h)
  have base : SatCtx (env 6 σ) Γ := fun _ h => raisedSat 6 σ rest _ (.tail _ h)
  have C := H.laws base
  exact ⟨C.World,C.mem,⟨C.reading⟩,
    readList σ ctx C.reading domain B.ZAx.sep tableMatrices tests⟩

theorem input_iff (H : Proofs a Γ) (domain : Proof (context6 a Γ P) (Top.domain a)) :
    InputOfTests a (context6 a Γ P) ↔ Seven a (context6 a Γ P) :=
  ⟨sevenOfInput domain,inputOfSeven H domain⟩

theorem components (H : Proofs a Γ) (tests : Seven a (context6 a Γ P))
    (fields : Premises a (context6 a Γ P)) : Components a (context6 a Γ P) :=
  componentsOfTests (inputOfSeven H fields.labels tests) fields

#print axioms Laws.reading
#print axioms Proofs.laws
#print axioms adjacent
#print axioms input_iff
#print axioms components
end LTF.TOP2.Interface.Typed
