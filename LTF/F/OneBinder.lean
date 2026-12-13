import LTF.F.LinkedCover
import LTF.F.NamePairs

/-! The first named digit cannot be compared at H5's bottom level.
For a single binder this gives an exact test without a path variable. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

private theorem noSimAt {n : Nat} (σ : Fin n → M) (f : Sub 10 n) :
    ¬ sat σ ((LTF.Endpoint.Raw.sim LTF.Endpoint.Signs.interior).sub f) := by
  rw [sat_sub]
  exact sound noInteriorPair _

theorem excludesDigit (ρ : Fin 3 → M) (i r u z j t m w e v x : M)
    (h : sat (env ρ i r u z j) LTF.Endpoint.extra)
    (tag : ρ 2 = pair t m) (hj : lt j t)
    (hw : Gets u (num 3) w) (he : Gets w (num 0) e)
    (hv : Gets z j v) : ¬ Gets e j x := by
  intro hx
  simp only [LTF.Endpoint.extra,LaverReflection.each,LaverReflection.arr,
    LTF.Endpoint.Signs.get,sat,sat_read] at h
  have same := h t m tag hj w hw e he x hx v hv
  exact noSimAt _ _ same

theorem noHead (ρ : Fin 3 → M) (i r u z t m w e x : M)
    (allJ : ∀ j, lt j i → sat (env ρ i r u z j) (groups LTF.Endpoint.test))
    (pos : lt (num 0) i) (tag : ρ 2 = pair t m) (ht : lt (num 0) t)
    (hw : Gets u (num 3) w) (he : Gets w (num 0) e) :
    ¬ Gets e (num 0) x := by
  have hu := loadAll LTF.Endpoint.test ρ i r u z allJ
  obtain ⟨c,_,hz,_⟩ := (groupAt LTF.Endpoint.test (ext z (ext r (ext i ρ)))
    u (num 0) hu pos t m tag).1 rfl
  obtain ⟨v,hv⟩ := get_of_drop hz ht
  have g := allJ (num 0) pos
  rw [groups,Group.test,sat_and,sat_and,LTF.Endpoint.test,linked,sat_and] at g
  exact excludesDigit ρ i r u z (num 0) t m w e v x g.1.2.2 tag ht hw he hv

def CanOpen (ρ : Fin 3 → M) (t m k : M) :=
  ∃ v x, v = pair x (num 0) ∧
    sat (ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))) LTF.Endpoint.block.number ∧
    sat (ext v (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation

theorem liftOpening (ρ : Fin 3 → M) (i r z u t m k : M) (h : CanOpen ρ t m k) :
    ∃ v, sat (ext v (ext (num 0) (ext k (frame ρ i r z u t m))))
      (decision LTF.Endpoint.block) := by
  let D := LTF.Endpoint.block
  let goal := Form.and (Chase.child (Block.domain D)) (Chase.childAt (Block.body D))
  let σ := frame ρ i r z u t m
  have rule := sound (Code.minimum Joint.order goal) (ext (num 0) (ext k σ))
  rw [sat,sat_ex,sat_ex] at rule
  apply rule
  obtain ⟨v,x,eq,numX,body⟩ := h
  let η := ext v (ext (num 0) (ext k σ))
  refine ⟨v,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · rw [Chase.child,sat_ex]
    refine ⟨x,(sat_and ..).mpr ⟨eq,?_⟩⟩
    rw [Block.domain,sat_sub]
    have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
        ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ))))) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [b]
    exact numX
  · rw [Chase.childAt,sat_sub,Block.body,sat_sub]
    have a : (fun j => val (fun s => val η ((Sub.shift 10).up s)) (Block.fields.up.up j)) =
        ext v (ext k (ext m (ext t ρ))) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [a]
    exact body

theorem oneBlock_iff (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (m : M) (hb : ρ 2 = pair (S (num 0)) m) :
    (∀ i, Bundle LTF.Endpoint.test ρ i) ↔
    ¬ CanOpen ρ (S (num 0)) m (num 0) := by
  let t : M := S (num 0)
  constructor
  · intro every opening
    obtain ⟨r,u,z,_,allJ⟩ := every t
    have pos : lt (num 0) t := zero_lt_succ _
    let σ := frame ρ t r z u t m
    have hu := loadAll LTF.Endpoint.test ρ t r u z allJ
    have compat : sat σ (Block.compatible LTF.Endpoint.block graphs) :=
      linkAt LTF.Endpoint.extra LTF.Endpoint.block _ u t m hu pos hb
    rw [Block.compatible,sat_and,sat_and] at compat
    have top := compat.1
    rw [Block.top,sat_inst,atCount] at top
    have path : sat (ext (num 0) (ext t σ)) LTF.Endpoint.block.path := top
    obtain ⟨w,hw⟩ := (sat_ex ..).mp path
    have g := ((sat_and ..).mp hw).1
    have field : Gets u (num 3) w := (sat_read ..).mp g
    have p := (pathAt σ w t (num 0) field).mp path
    have keep := compat.2.1
    rw [Chase.keep,sat] at keep
    have a := keep (num 0)
    rw [sat] at a
    have b := a (num 0)
    rw [sat,parentPath σ w _ _ field] at b
    have carry := b p
    rw [sat] at carry
    obtain ⟨v,hv⟩ := liftOpening ρ t r z u t m (num 0) opening
    have child := carry v hv
    rw [Chase.childAt,sat_sub] at child
    have f : (fun j => val (ext v (ext (num 0) (ext (num 0) σ))) ((Sub.shift 10).up j)) =
        ext v (ext (num 0) σ) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [f,pathAt σ w _ _ field] at child
    obtain ⟨_,x,eq,_⟩ := chosenChild ρ ctx t r z u t m (num 0) v hv
    apply noHead ρ t r u z t m w v x allJ pos hb pos field child
    rw [eq]
    exact gets_first _ _
  · intro no
    refine blankBundle ρ ctx t m hb ?_ ?_
    · intro yes
      exact succ_ne_zero _ (nilLength (signLength ρ ctx m t (num 0) yes))
    · intro i r z u k _ v hv
      obtain ⟨ht,x,e,n,body⟩ := chosenChild ρ ctx i r z u t m k v hv
      have eq : num 0 = k := succ_inj ht
      subst k
      exact no ⟨v,x,e,n,body⟩

#check oneBlock_iff
#print axioms excludesDigit
#print axioms oneBlock_iff
end LTF.F.Live.Names
