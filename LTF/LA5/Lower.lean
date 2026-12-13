import LTF.LA5.Visit
import LTF.LA5.Record

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

open LTF.F.Joint.Decode (coordinate emptyEq)

private def trajectory (s t p j x y : M) : Prop :=
  sat (ext s (ext t (ext p (ext j (ext x (ext y Fin.elim0))))))
    (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

omit [IsPA M] in
private theorem pathAt (ρ : Fin n → M) (s t p j x y : Term n) :
    sat ρ (orbit s t p j x y) ↔
      trajectory (val ρ s) (val ρ t) (val ρ p) (val ρ j) (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 6 n :=
    Fin.cases s (Fin.cases t (Fin.cases p (Fin.cases j (Fin.cases x (Fin.cases y Fin.elim0)))))
  have h := sat_sub ρ σ (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  rw [Erase.path] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ s) (ext (val ρ t) (ext (val ρ p)
      (ext (val ρ j) (ext (val ρ x) (ext (val ρ y) Fin.elim0))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

private def under (x y : M) :=
  sat (ext x (ext y Fin.elim0)) (cellBelow (.var 0) (.var 1))

omit [IsPA M] in
private theorem cellAt (ρ : Fin n → M) (x y : Term n) :
    sat ρ (cellBelow x y) ↔ under (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 2 n := Fin.cases x (Fin.cases y Fin.elim0)
  have h := sat_sub ρ σ (cellBelow (.var 0) (.var 1))
  rw [Erase.cell] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ x) (ext (val ρ y) Fin.elim0) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

/- The six-slot projection also used by LA6.Empty (e339290).
Factor it before specializing the slot of the prospective member. -/
private def left : Form 10 := Signs.below (slot 4) (slot 6) (slot 9) 10
private def right : Form 10 := Signs.below (slot 4) (slot 6) (slot 8) 10

private def body (r j x : Term 16) : Form 16 :=
  .and (I.Trial.read r (.num 0) (.var 5))
    (.and (I.Trial.read r (.num 2) (.var 4))
    (.and (I.Trial.read r (.num 4) (.var 3))
    (.and (I.Trial.read r (.num 6) (.var 2))
    (.and (I.Trial.read (.var 2) (.num 0) (.var 1))
    (.and (orbit (.var 5) (.var 4) (.var 3) j (.var 1) (.var 0))
      (cellBelow x (.var 0)))))))

private def line (r j x s t p l u v : M) :=
  Gets r (num 0) s ∧ Gets r (num 2) t ∧ Gets r (num 4) p ∧ Gets r (num 6) l ∧
    Gets l (num 0) u ∧ trajectory s t p j u v ∧ under x v

private theorem bodyAt (ρ : Fin 16 → M) (r j x : Term 16) :
    sat ρ (body r j x) ↔
      line (val ρ r) (val ρ j) (val ρ x) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [body,sat_and,sat_read,pathAt,cellAt] <;> rfl

omit [IsPA M] in
private theorem sixEx (ρ : Fin 10 → M) (f : Form 16) :
    sat ρ (.ex (.ex (.ex (.ex (.ex (.ex f)))))) ↔
    ∃ s t p l u v, sat (ext v (ext u (ext l (ext p (ext t (ext s ρ)))))) f := by
  simp only [sat_ex]

private def below (r j x : M) := ∃ s t p l u v, line r j x s t p l u v

private theorem belowAt (ρ : Fin 10 → M) (i : Fin 10) :
    sat ρ (.ex (.ex (.ex (.ex (.ex (.ex
      (body (.var 11) (.var 9) (.var i.succ.succ.succ.succ.succ.succ)))))))) ↔
      below (ρ 5) (ρ 3) (ρ i) := by
  rw [sixEx]
  simp only [bodyAt] <;> rfl

theorem leftRoot (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) left) : sat (ext rootName (ext y ρ)) left := by
  have b := (belowAt (ext x (ext y ρ)) 0).mp h
  obtain ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,_⟩ := b
  refine (belowAt (ext rootName (ext y ρ)) 0).mpr ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,?_⟩
  exact number_below (ext rootName (ext v Fin.elim0)) (.var 0) (.var 1) (num 0) rfl

theorem rightRoot (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) right) : sat (ext rootName (ext y ρ)) right :=
  (belowAt (ext rootName (ext y ρ)) 1).mpr ((belowAt (ext x (ext y ρ)) 1).mp h)

omit [IsPA M] in
theorem edgeAt (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) ↔
    sat (ext x (ext y ρ)) edge := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ edge)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩
  | ⟨8,_⟩ | ⟨9,_⟩ => rfl
  | ⟨j+10,h⟩ => omega

end LTF.LA5
