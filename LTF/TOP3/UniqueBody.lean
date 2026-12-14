import LTF.TOP3.UniqueSource
import LTF.TOP3.ExpiryForward

/-! Interpret two simultaneous evaluations with the same input as
updates of one world. Installation order in the image formula is
output then input. The uniqueness clause binds input first. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

open Expiry (Evaluated)
variable {B₀ : Prefix (Env.slots p d) r} {c : M}

theorem reorder {e q : M} (s : Env.Off d b (num 0) w.arg e)
    (t : Env.At d b e (num 0) x)
    (hit : Env.Off d b (num 1) w.arg q)
    (v : Env.Off d b (num 0) q y) (a : Env.At d b y (num 0) x)
    (p : Env.Good P d b (w.col (num 0)) e)
    (g : Env.Good P d b (w.col (num 0)) y) : Env.Off d b (num 1) e y := by
  intro z ne j
  by_cases eq : z = num 0
  · subst z
    constructor
    · intro r
      rw [p.unique r t]
      exact a
    · intro r
      rw [g.unique r a]
      exact t
  exact ((s z eq _).symm.trans (hit z ne _)).trans (v z eq _)

theorem loadAnswer
    (body : ∀ u : Point L (Env.slots p d), B₀.holds u.arg u.col → A u)
    (hit : Evaluated p raw B₀ w.col c w.arg x y)
    (e : Alt (num 0) w v)
    (a : Env.At d b v.arg (num 0) x) :
    ∃ u : Point L (Env.slots p d), Alt (num 1) v u ∧ A u ∧
      Env.At d b u.arg (num 1) y := by
  obtain ⟨_,q,t,r,s,g,z,k,p₁⟩ := hit
  let u : Point L (Env.slots p d) := ⟨w.col,w.time,t,w.bound,w.src,w.front,g⟩
  refine ⟨u,⟨e.1.symm,e.2.1.symm,?_⟩,body u p₁,k⟩
  refine reorder (w := w) e.2.2 a r s z ?_ g
  rw [e.2.1]
  exact v.valid

theorem compareAnswers {E : Relation P k} {hi : le (S k) H}
    (body : ∀ u : Point L (Env.slots p d), B₀.holds u.arg u.col → A u)
    (left : Evaluated p raw B₀ w.col c w.arg x y)
    (right : Evaluated p raw B₀ w.col c w.arg x z)
    (e : Alt (num 0) w v)
    (a : Env.At d b v.arg (num 0) x)
    (diff : (oppositeAt E).holds (y,z) w.col) :
    disagreement E hi A v := by
  obtain ⟨u,h,u₁,u₂⟩ := loadAnswer (A := A) body left e a
  obtain ⟨o,t,o₁,o₂⟩ := loadAnswer (A := A) body right e a
  refine ⟨u,h,o,y,z,follow (reverse h) t,u₁,o₁,u₂,o₂,?_⟩
  rw [← h.2.1,← e.2.1]
  exact diff

#print axioms compareAnswers
end LTF.TOP3.Command.Heredity.Unique
