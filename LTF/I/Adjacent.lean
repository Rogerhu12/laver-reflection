import LTF.I.Consequence
import LTF.A.Definable

/-! Adjacent levels at the active numeral. Use a graph for the
inclusion, so that its computation need not be a term of PA. -/
namespace LTF.I
open Laver.Arith
open A.Model

/-- The eight ambient slots are m,t,z,r,i,d,a,b. All predicates
below keep that entire environment. In a binary predicate the first
argument occupies slot zero. -/
structure Levels where
  lower : Form 9
  upper : Form 9
  copy : Form 10
  edge : Form 10
  sim : Form 10

namespace Levels
variable {M : Type} [Ops M] (a : Levels)

private def one (k : Nat) (p : Form 9) (i : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var i) (fun l => .var (param k l)))

private def two (k : Nat) (p : Form 10) (i j : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var i) (Fin.cases (.var j) (fun l => .var (param k l))))

private def root (k : Nat) (ρ : Fin (8+k) → M) : Fin 8 → M := fun i => ρ (param k i)

omit [Ops M] in
private theorem peel (k : Nat) (ρ : Fin (8+k) → M) (x : M) :
    root (k+1) (ext x ρ) = root k ρ := rfl

private theorem sat_one (k : Nat) (ρ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat ρ (one k p i) ↔ sat (ext (ρ i) (root k ρ)) p := by
  rw [one, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext l
  refine Fin.cases ?_ (fun j => ?_) l <;> rfl

private theorem sat_two (k : Nat) (ρ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat ρ (two k p i j) ↔ sat (ext (ρ i) (ext (ρ j) (root k ρ))) p := by
  rw [two, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun u => ?_) t <;> rfl

def unitRow : Form 8 :=
  .ex (.all (.iff (two 2 a.edge 0 1) (.ex (two 3 a.copy 0 1))))

def slice : Form 8 :=
  .all (.ex (.all (.iff (two 3 a.edge 0 1) (.and (two 3 a.edge 0 2) (one 3 a.upper 0)))))

def upward : Form 8 :=
  .all (.imp (.all (.imp (two 2 a.edge 0 1) (one 2 a.upper 0))) (one 1 a.upper 0))

def preserves : Form 8 :=
  .all (.all (.imp (two 2 a.copy 1 0) (.iff (one 2 a.lower 1) (one 2 a.upper 0))))

/-- v,u,t. A representative of v is a raw member of u or t. -/
def member (j : Fin 12) : Form 11 :=
  .ex (.and (two 4 a.edge 0 j) (.and (one 4 a.upper 0) (two 4 a.sim 0 1)))

def conditions (result : Form 11) : Form 11 :=
  .imp (one 3 a.upper 1) (.imp (two 3 a.sim 2 1) (.imp (one 3 a.upper 0) result))

def invariant : Form 8 :=
  .all (.imp (one 1 a.upper 0) (.all (.all
    (a.conditions (.iff (a.member 2) (a.member 3))))))

/-- x,y,v,u,t. A lower representative x has image y equivalent to v. -/
def image : Form 11 :=
  .ex (.ex (.and (two 5 a.copy 0 1) (.and (one 5 a.lower 0) (two 5 a.sim 1 2))))

def raw : Form 9 :=
  .all (.iff (two 2 a.edge 0 1) (.and (.ex (two 3 a.copy 0 1)) (one 2 a.upper 0)))

def represented : Form 8 :=
  .ex (.and (one 1 a.upper 0) (.and a.raw
    (.all (.all (a.conditions (.iff (a.member 2) a.image))))))

variable (Γ : Context 8)
def Unit : Prop := Proof Γ a.unitRow
def Trim : Prop := Proof Γ a.slice
def WellFounded : Prop := Proof Γ a.upward
def Inclusion : Prop := Proof Γ a.preserves
def Invariant : Prop := Proof Γ a.invariant

set_option maxHeartbeats 1200000 in
theorem represent (u : a.Unit Γ) (trim : a.Trim Γ) (wf : a.WellFounded Γ)
    (inc : a.Inclusion Γ) (inv : a.Invariant Γ) : Proof Γ a.represented := by
  apply consequence
  intro M ops pa ρ h
  have first := soundCtx u ρ h
  have cut := soundCtx trim ρ h
  have good := soundCtx wf ρ h
  have lift := soundCtx inc ρ h
  have changeRep := soundCtx inv ρ h
  simp only [unitRow, slice, upward, preserves, invariant, member, conditions,
    represented, image, raw, sat, sat_ex, sat_and, sat_iff, sat_one 1, sat_one 2, sat_one 3, sat_one 4, sat_one 5,
    sat_two 2, sat_two 3, sat_two 4, sat_two 5,
    peel 0, peel 1, peel 2, peel 3, peel 4] at first cut good lift changeRep ⊢
  obtain ⟨b,hb⟩ := first
  obtain ⟨t,ht⟩ := cut b
  have ok := good t (fun y hy => ((ht y).mp hy).2)
  refine ⟨t,ok,fun v => (ht v).trans (and_congr (hb v) Iff.rfl),?_⟩
  intro w v hw eq hv
  apply (changeRep t ok w v hw eq hv).trans
  constructor
  · rintro ⟨y,hy,wy,sy⟩
    obtain ⟨x,hx⟩ := (hb y).mp ((ht y).mp hy).1
    exact ⟨y,x,hx,(lift x y hx).mpr wy,sy⟩
  · rintro ⟨y,x,hx,wx,sy⟩
    have wy := (lift x y hx).mp wx
    exact ⟨y,(ht y).mpr ⟨(hb y).mpr ⟨x,hx⟩,wy⟩,wy,sy⟩

end Levels
end LTF.I
