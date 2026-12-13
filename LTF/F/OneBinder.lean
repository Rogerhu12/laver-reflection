import LTF.F.LinkedCover
import LTF.F.NamePairs

/-! The bottom comparison in H5.extra excludes every actual named digit. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

private def extraWith (p : Form 14) : Form 8 :=
  .all (.all (.imp (.eq (.var 9) (B.Internal.pairT (.var 1) (.var 0)))
    (.imp (.lt (.var 2) (.var 1))
      (.all (.imp (I.Trial.read (.var 5) (.num 3) (.var 0))
        (.all (.imp (I.Trial.read (.var 1) (.num 0) (.var 0))
          (.all (.imp (I.Trial.read (.var 1) (.var 5) (.var 0))
            (.all (.imp (I.Trial.read (.var 7) (.var 6) (.var 0)) p)))))))))))

private theorem extraShape : ∃ f : Sub 10 14, LTF.Endpoint.extra =
    extraWith ((LTF.Endpoint.Raw.sim LTF.Endpoint.Signs.interior).sub f) :=
  let frame := LTF.Endpoint.Signs.frameAt (LaverReflection.slot 4) (LaverReflection.slot 3)
    (LaverReflection.N 0) (LaverReflection.N 0)
  ⟨Fin.cases (.var 1) (Fin.cases (G.UnitPA.beta (.var 0)) (fun j => frame j 14)),rfl⟩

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
  obtain ⟨f,eq⟩ := extraShape
  rw [eq] at h
  simp only [extraWith,sat,sat_read] at h
  exact noSimAt _ f (h t m tag hj w hw e he x hx v hv)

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
