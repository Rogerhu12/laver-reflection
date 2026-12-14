import LTF.TOP3.OrbitReject
import LTF.TOP3.CommandBind

/-! At every move, a newly installed name is allowed to range over
the whole tuple domain of the image time. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l r : M} {T : Table s t}
variable {P : Slots T h X}

structure Edit (P : Slots T h X) where
  alter : M → X → X → Prop
  refl : ∀ i x, alter i x x
  move : ∀ {i a x y j}, P.ok a x → P.ok a y → alter i x y → Row T h j →
    lt (T.action j a) s → alter i (P.push j x) (P.push j y)

variable {L : Series T h H l}

namespace Edit
variable (e : Edit P)

def under (i : M) (w v : Point L P) :=
  w.time = v.time ∧ w.col = v.col ∧ e.alter i w.arg v.arg

theorem changes (L : Series T h H l) (i : M) :
    Changes (Test.top (Point.frame L P)) (e.under i) := by
  refine ⟨fun _ => ⟨rfl,rfl,e.refl ..⟩,?_⟩
  intro w v u n step _ hit
  change Point.Step n w v at step
  obtain ⟨time,col,alt⟩ := hit
  have old := u.valid
  rw [← col] at old
  have lo : le (w.col (num 0)) (v.col (num 0)) := by
    rcases zero_le n with pos|z
    · exact le_of_lt ((Point.forward step pos).before (zero_le _) (zero_le _))
    · rw [← z] at step
      rw [Point.same step]
      exact le_refl _
  have ok := P.extend old lo (v.front.bound (zero_le _))
  let a : Point L P := ⟨v.col,v.time,u.arg,v.bound,v.src,v.front,ok⟩
  refine ⟨a,?_,rfl,rfl,?_⟩
  · obtain ⟨b,_,p,hp,wc,vc⟩ := step
    exact ⟨by rw [← time]; exact b,rfl,p,hp,by rw [← col,← time,wc],vc⟩
  · change e.alter i v.arg u.arg
    rw [step.2.1]
    exact alt

def counter (i : M) (A : Prefix P r) : Prefix P r where
  holds x C := ∃ y, P.ok (C (num 0)) y ∧ e.alter i x y ∧ A.holds y C
  move := by
    intro C x j f a hj m yes
    obtain ⟨y,b,z,hy⟩ := yes
    have small := (f.map m).bound (zero_le _)
    exact ⟨P.push j y,P.valid b hj small,e.move a b z hj small,A.move f b hj m hy⟩
  raise := by
    intro C D x f g _ eq z yes
    obtain ⟨y,b,a,hy⟩ := yes
    have l : le (C (num 0)) (D (num 0)) := by
      rcases zero_le r with pos|q
      · exact .inr (eq _ pos)
      · rw [q]
        exact z
    exact ⟨y,P.extend b l (g.bound (zero_le _)),a,A.raise f g b eq z hy⟩

theorem projected (i : M) (A : Prefix P r) (L : Series T h H l)
    (hr : le r H) (w : Point L P) :
    (e.counter i A).test L hr w ↔
      ∃ v, e.under i w v ∧ (Test.top (Point.frame L P)) v ∧ A.test L hr v := by
  constructor
  · rintro ⟨y,b,a,hy⟩
    let v : Point L P := ⟨w.col,w.time,y,w.bound,w.src,w.front,b⟩
    exact ⟨v,⟨rfl,rfl,a⟩,trivial,hy⟩
  · rintro ⟨v,⟨_,f,a⟩,_,p⟩
    change A.holds v.arg v.col at p
    refine ⟨v.arg,?_,a,?_⟩
    · rw [f]
      exact v.valid
    · rw [f]
      exact p

end Edit
#print axioms Edit.changes
#print axioms Edit.projected
end LTF.TOP3.Command
