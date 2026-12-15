import LTF.GROWTH.Small.Realize
import LTF.GROWTH.Small.Doubling
import LTF.GROWTH.Small.Start

/-! The small-trial theorem, including the choice of the long buffer
before the input k. No finite witness assumption is needed here. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem build {f : M → M} (hl : lt (num 0) l) (hp : lt (num 5) H) (len : le l H)
    (a : Ladder (tip (reserve H l)) f) :
    Scale.Build l H (f (S (S (reserve H l)))) := by
  intro m k s q w room hit
  let r := reserve H l
  have pos := a.before.pos (zero_lt_succ _)
  obtain ⟨c,t,D,e⟩ := field hit
  have bound := scaleRoom D q pos e
  have low : lt (Scale.size m) s :=
    lt_of_le_of_lt (le_mul_of_pos_right _ (two_pow_pos _)) bound
  have two := lt_trans (lt_of_lt_of_le (num_lt.mpr (by decide : 2 < 32)) q) low
  have one := lt_trans (num_lt.mpr (by decide : 1 < 2)) two
  obtain ⟨K,A,g,u,v⟩ := startSpine D a q w hit e
  obtain ⟨j,p,h,z⟩ := paid room (firstPaid a w q)
  have buffer := g.buffer low two u v
  obtain ⟨x,march,b⟩ := g.preface (reserveEnough H l) buffer z
  exact g.realize (le_refl r) t one hp hl len p h march b

theorem geometry : Scale.Geometry := by
  intro A _ _ period l H hl hp len
  obtain ⟨f,d⟩ := ladder period (tip (reserve H l))
  exact ⟨f (S (S (reserve H l))),d.before.pos (zero_lt_succ _),build hl hp len d⟩

#print axioms geometry
end LTF.GROWTH.Small

namespace LTF.GROWTH

theorem small : SmallTrial := Scale.smallOfGeometry Small.geometry

#check (small : SmallTrial)
#print axioms small
end LTF.GROWTH
