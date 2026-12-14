import LTF.F.LinkedCover
import LTF.F.NamePairs

/-! The bottom comparison in H5.extra excludes every actual named digit. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

private theorem noQuotient {n : Nat} (σ : Fin n → M)
    (f : LTF.Endpoint.Signs.Frame) (s : Form 10) (x y : LaverReflection.T)
    (h : Proof [] (.neg (LTF.Endpoint.Raw.sim s))) :
    ¬ sat σ ((LTF.Endpoint.Signs.quotient f s).same x y n) := by
  change ¬ sat σ (LTF.Endpoint.Signs.binary f (LTF.Endpoint.Raw.sim s) x y n)
  rw [LTF.Endpoint.Signs.binary,sat_sub]
  exact sound h _

private theorem noBottom {n : Nat} (σ : Fin n → M) (u i x y : LaverReflection.T) :
    ¬ sat σ ((LTF.Endpoint.Signs.bottom u i).same x y n) :=
  noQuotient σ (LTF.Endpoint.Signs.frameAt u i (LaverReflection.N 0) (LaverReflection.N 0))
    LTF.Endpoint.Signs.interior x y noInteriorPair

open LaverReflection (each arr less N)

private def compareNames (same : LaverReflection.T → LaverReflection.T → LaverReflection.F) : Form 8 :=
  let j := LaverReflection.slot 7
  let z := LaverReflection.slot 6
  let u := LaverReflection.slot 5
  (each fun t => each fun m =>
    arr (fun n => Form.eq (LaverReflection.slot 0 n) (B.Internal.pairT (t n) (m n)))
      (arr (less j t) (each fun p => arr (LTF.Endpoint.Signs.get u (N 3) p)
        (each fun e => arr (LTF.Endpoint.Signs.get p (N 0) e)
          (each fun x => arr (LTF.Endpoint.Signs.get e j x)
            (each fun v => arr (LTF.Endpoint.Signs.get z j v)
              (same x (fun n => G.UnitPA.beta (v n))))))))) 8

private theorem excludeAt (cmp : LaverReflection.T → LaverReflection.T → LaverReflection.F)
    (none : ∀ (σ : Fin 14 → M) (a b : LaverReflection.T), ¬ sat σ (cmp a b 14))
    (ρ : Fin 3 → M) (i r u z j t m w e v x : M)
    (h : sat (env ρ i r u z j) (compareNames cmp))
    (tag : ρ 2 = pair t m) (hj : lt j t)
    (hw : Gets u (num 3) w) (he : Gets w (num 0) e)
    (hv : Gets z j v) : ¬ Gets e j x := by
  intro hx
  simp only [compareNames,LaverReflection.each,LaverReflection.arr,
    LTF.Endpoint.Signs.get,sat,sat_read] at h
  exact none _ _ _ (h t m tag hj w hw e he x hx v hv)

theorem excludesDigit (ρ : Fin 3 → M) (i r u z j t m w e v x : M)
    (h : sat (env ρ i r u z j) LTF.Endpoint.extra)
    (tag : ρ 2 = pair t m) (hj : lt j t)
    (hw : Gets u (num 3) w) (he : Gets w (num 0) e)
    (hv : Gets z j v) : ¬ Gets e j x := by
  let s := LaverReflection.slot 4
  let d := LaverReflection.slot 3
  exact excludeAt (LTF.Endpoint.Signs.bottom s d).same (fun σ => noBottom σ s d)
    ρ i r u z j t m w e v x h tag hj hw he hv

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

#print axioms excludesDigit
#print axioms noHead
end LTF.F.Live.Names
