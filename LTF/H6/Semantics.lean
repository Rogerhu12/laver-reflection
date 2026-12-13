import LTF.H6.Adjacent
import LTF.H6.Extensional

/-! Decode the concrete arithmetic template including every quantifier.
The subtype is used only to interpret the original B.Fm in a PA model. -/
namespace LTF.H6
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env pop atRel atUn)
open Names (ord domain mem boundary)

variable {M : Type} [Ops M]
abbrev Obj (h : M) := {x : M // Names.domain x h}
def rel {h : M} (x y : Obj h) := Names.mem x.val y.val

namespace Semantics
variable [IsPA M] {j : Nat} {h : M}

theorem extensional {x y : Obj h} (e : ∀ z, rel z x ↔ rel z y) : x = y := by
  apply Subtype.ext
  apply Names.extensional x.property y.property
  intro w
  constructor
  · intro m
    exact (e ⟨w,Names.initial x.property m⟩).mp m
  · intro m
    exact (e ⟨w,Names.initial y.property m⟩).mpr m

theorem member (t : Term 8) (ρ : Fin (8+j) → M) (x y : Fin (8+j))
    (d : domain (ρ y) (S (val (env j ρ) t))) :
    sat ρ (Top.member (adjacent t) j x y) ↔ mem (ρ x) (ρ y) := by
  simp only [Top.member,sat_ex,sat_and,atRel (j+1),atUn (j+1),pop j]
  constructor
  · rintro ⟨w,e,_,q⟩
    have eq : w = ρ x := q
    exact eq ▸ ((Adjacent.edge t (env j ρ) w (ρ y)).mp e).1 d
  · intro e
    exact ⟨ρ x,(Adjacent.edge t _ _ _).mpr ((Adjacent.typed d).mpr e),
      (Adjacent.high t _ _).mpr (Names.initial d e),rfl⟩

theorem interpret (t : Term 8) (p : B.Fm) (ρ : Fin (8+j) → M)
    (f : Nat → Fin (8+j)) (θ : Nat → Obj h)
    (height : S (val (env j ρ) t) = h) (agree : ∀ i, ρ (f i) = (θ i).val) :
    sat ρ (Top.interpret (adjacent t) j f p) ↔ B.Fm.Holds rel θ p := by
  induction p generalizing j θ with
  | eq x y =>
    rw [Top.interpret,atRel j,Adjacent.sim,agree,agree,B.Fm.Holds]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | mem x y =>
    have d : domain (ρ (f y)) (S (val (env j ρ) t)) := by
      rw [height,agree]
      exact (θ y).property
    rw [Top.interpret,member _ _ _ _ d,agree,agree]
    rfl
  | neg p ih =>
    rw [Top.interpret,sat,B.Fm.Holds,ih ρ f θ height agree]
  | imp p q ih jh =>
    rw [Top.interpret,sat,B.Fm.Holds,ih ρ f θ height agree,jh ρ f θ height agree]
  | all i p ih =>
    let g := fun k => if k = i then (0 : Fin (8+(j+1))) else (f k).succ
    have go (w : Obj h) : sat (ext w.val ρ) (Top.interpret (adjacent t) (j+1) g p) ↔
        B.Fm.Holds rel (B.Fm.setAt θ i w) p := by
      apply ih (ext w.val ρ) g (B.Fm.setAt θ i w)
      · rw [pop j]
        exact height
      intro k
      by_cases e : k = i
      · simp [B.Fm.setAt,g,e]
      · simp [B.Fm.setAt,g,e,agree]
    rw [Top.interpret,sat,B.Fm.Holds]
    constructor
    · intro all w
      apply (go w).mp
      apply all w.val
      rw [atUn (j+1),pop j,Adjacent.high,height]
      exact w.property
    · intro all z dz
      rw [atUn (j+1),pop j,Adjacent.high,height] at dz
      exact (go ⟨z,dz⟩).mpr (all ⟨z,dz⟩)

def index (j i : Nat) : Fin (8+j) := ⟨j - 1 - i,by omega⟩

theorem part (t : Term 8) (p : B.ArithGraph.Scoped j) (ρ : Fin (8+j) → M)
    (θ : Nat → Obj h) (height : S (val (env j ρ) t) = h)
    (agree : ∀ i, ρ (index j i) = (θ i).val) :
    sat ρ (Top.part (adjacent t) j p) ↔ B.Fm.Holds rel θ p.body :=
  interpret t p.body ρ (index j) θ height agree

#print axioms interpret
end Semantics
end LTF.H6
