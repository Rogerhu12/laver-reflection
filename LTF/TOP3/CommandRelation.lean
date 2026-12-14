import LTF.TOP3.CommandLocal
import LTF.TOP3.CommandForms

/-! Substitution with equality interpreted by a relation on assignments.
Every logical operation has an explicit cost. Only the atomic formulas
must provide their own contradiction bounds. -/
namespace LTF.TOP3.Command
open LTF.A.Model
variable {M W : Type} [Ops M] {F : Frame M W}

structure Parallel (F : Frame M W) where
  rel : W → W → Prop
  symm : ∀ {w u}, rel w u → rel u w
  step : ∀ {n w v u}, F.Step n w v → rel w u → ∃ z, F.Step n u z ∧ rel v z
  move : ∀ {w v u}, F.Move w v → rel w u → ∃ z, F.Move u z ∧ rel v z

namespace Parallel
variable {E : Parallel F} {A B C : Sign F} {n m : M} {w u v : W}

def sees (E : Parallel F) (P : Test F) : Test F where
  holds w := ∃ u, E.rel w u ∧ P u
  stable := by
    rintro n w v e ⟨u,t,p⟩
    obtain ⟨z,f,k⟩ := E.step e t
    exact ⟨z,k,P.stable f p⟩
  cov := by
    rintro w v e ⟨u,t,p⟩
    obtain ⟨z,f,k⟩ := E.move e t
    exact ⟨z,k,P.cov f p⟩

def Bound (E : Parallel F) (n : M) (A : Sign F) :=
  Closes n ((E.sees A.neg).both A.pos)

theorem Bound.reject (a : E.Bound n A) (b : F.Step (S n) w v)
    (r : E.rel w u) (g : A.neg u) : A.neg v :=
  A.reject.abstracted (P := E.sees A.neg) a b ⟨u,r,g⟩

theorem Bound.reverse (a : Closes n ((E.sees A.pos).both A.neg)) :
    E.Bound n A := by
  rintro w v e ⟨⟨u,r,b⟩,p⟩
  obtain ⟨z,f,_⟩ := E.step e r
  exact a f ⟨⟨w,E.symm r,p⟩,b⟩

theorem Bound.flip (a : E.Bound n A) (eq : B.pos = A.neg) :
    E.Bound (S n) B := by
  apply Bound.reverse
  rintro w v e ⟨⟨u,r,b⟩,g⟩
  rw [eq] at b
  refine B.reject.clash ?_ (B.neg.stable e g)
  rw [eq]
  exact a.reject e r b

def Updates (E : Parallel F) (R : W → W → Prop) :=
  ∀ {w u t}, E.rel w u → R w t → ∃ y, R u y ∧ E.rel t y

variable [IsPA M]

theorem Bound.all {R : W → W → Prop} {K : Test F} (a : E.Bound n A)
    (q : Universal (Test.top F) R A B K) (g : Changes (Test.top F) R) (m : E.Updates R) :
    E.Bound (S (S n)) B := by
  apply Bound.reverse
  apply Reject.prove (C := B) q.rejects
  rintro w v e ⟨⟨u,r,b⟩,k⟩
  obtain ⟨t,ht,_,no⟩ := (q.read trivial).mp k
  obtain ⟨y,hy,eq⟩ := m r ht
  obtain ⟨z,f,_⟩ := E.step e r
  obtain ⟨x,j,l⟩ := g.lift f trivial hy
  have bad := a.reject j (E.symm eq) no
  exact q.rejects.clash ((q.read trivial).mpr ⟨x,l,trivial,bad⟩) (B.pos.stable f b)

theorem Bound.weaken (a : E.Bound n A) (h : le n m) : E.Bound m A :=
  Closes.weaken a h

theorem Bound.arrow (a : E.Bound n A) (b : E.Bound m B) (g : Arrow A B C) :
    E.Bound (S (S (S (add n m)))) C := by
  apply Bound.reverse
  apply g.introduce
  rintro w v e ⟨⟨⟨u,r,p⟩,yes⟩,no⟩
  rw [add_comm,← succ_add,← succ_add] at e
  obtain ⟨x,h,j⟩ := F.split e
  obtain ⟨t,i,k⟩ := Frame.last h
  obtain ⟨z,q,l⟩ := E.step i r
  obtain ⟨y,step,same⟩ := E.step k l
  have bad := b.reject q (E.symm r) no
  have denied := A.reject.now (P := C.pos.both B.neg)
    (fun t hit => Reject.clash g ⟨hit,t.2⟩ t.1) step ⟨C.pos.stable q p,bad⟩
  exact a j ⟨⟨y,same,denied⟩,A.pos.stable h yes⟩

#print axioms Bound.arrow
#print axioms Bound.all
end Parallel
end LTF.TOP3.Command
