import LTF.GROWTH.Small.Marks

/-! Combine the prefix, observation block and bands in a single
environment with the original table certificate in slot 25. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {C} {A F : M → M} {K D : M}

theorem Spine.realize (g : Spine C r K A) (b : le (reserve H l) r)
    (f : TOP3.Trial.Table s c) (p : lt (num 1) s)
    (hp : lt (num 5) H) (hl : lt (num 0) l) (len : le l H)
    (pay : lt (num 0) k) (u : le i k)
    (h : Trail (Follows C A H) k (num 0) D) (live : lt (J C D (A r)) s) :
    ∃ η : Fin 33 → M, LTF.GROWTH.Trial.Realizes η l ∧ η 27 = H ∧
      LTF.GROWTH.Trial.Fits η i ∧ η 26 = s := by
  have hr := le_trans (reserveEnough ..) b
  have high := lt_of_lt_of_le hl len
  obtain ⟨n,ln⟩ := pos_is_succ hl
  obtain ⟨j,hj⟩ := pos_is_succ high
  have jh : le j H := by rw [hj]; exact le_of_lt (lt_succ_self _)
  obtain ⟨B,d,orb⟩ := g.save (firstBound hr) p
  obtain ⟨a,F,e⟩ := g.scene b high p h live
  obtain ⟨X,T,z,t,v,w⟩ := e.observed g (firstBound hr) p d
  have edge := g.prefixEdge hr high p pay h live
  obtain ⟨U,V,m⟩ := e.input g p hp hj.symm edge t
  have check := LTF.GROWTH.Small.realize ln.symm hp len hj.symm f
    (d _ jh) (d _ (le_refl _)) z orb v w m
  have fit := g.fits hr p d h live jh e.late
  refine ⟨_,check,rfl,?_,rfl⟩
  exact LTF.GROWTH.Trial.earlier (η := fill H s c T (J C (F (num 4)) (A (num 0)))
    (A j) (A H) a B X j n U V) fit u

#print axioms Spine.realize
end LTF.GROWTH.Small
