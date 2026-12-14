import LTF.TOP3.RelativeTransit

/-! Switching the comparison index. The same proof works in either
direction. The target index must bound both endpoint grades, even
when the source comparison is true. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

def Switch (J : Tower L R g m) (i k n : M) :=
  ∀ {C D x y}, Trace L n C D → P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    le (g x) k → le (g y) k → (J.level i).holds (x,y) C → (J.level k).holds (x,y) D

theorem bottomLeft (J : Tower L R g m) (d : le k m) (n : M) :
    J.Switch (num 0) k n := by
  intro C D x y e a b u v p
  obtain ⟨g,h,t⟩ := (J.base (e.starts (J.low (zero_le _))) a b).mp p
  rw [← t (le_antisymm g (zero_le _)) (le_antisymm h (zero_le _))]
  exact J.refl d (e.ends (J.low d)) e.stop (e.keep a) u

theorem bottomRight (J : Tower L R g m) (d : le i m) (n : M) :
    J.Switch i (num 0) n := by
  intro C D x y e a b u v p
  exact (J.base (e.ends (J.low (zero_le _))) (e.keep a) (e.keep b)).mpr
    ⟨u,v,(J.gate d (e.starts (J.low d)) a b p).2.2⟩

theorem switchMem (J : Tower L R g m) (sw : J.Switch i k n) (e : Trace L n C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (u : le (g x) k) (v : le (g y) (S k)) (p : (J.mem i).holds (x,y) C) :
    (J.mem k).holds (x,y) D := by
  obtain ⟨z,m,t⟩ := p
  have l : le (C (num 0)) (D (num 0)) := by
    rcases zero_or_succ n with rfl|⟨w,rfl⟩
    · obtain ⟨i,j,_,_,rfl,q⟩ := e.source
      rw [q,add_zero]
      exact le_refl _
    exact le_of_lt (e.forward.before (zero_le _) (zero_le _))
  exact ⟨z,R.up b l (e.stop.bound (zero_le _)) m,sw e a (R.member b m) u (J.lowerMember b v m) t⟩

theorem noMismatch (J : Tower L R g m) (d : le (S i) m) (l : le (S k) m)
    (sw : J.Switch i k n) (e : Trace L (S (S (S (S n)))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (u : le (g x) (S k)) (v : le (g y) (S k))
    (p : (J.level (S i)).holds (x,y) C) (bad : miss (J.mem k) C x y) : False := by
  obtain ⟨z,o,⟨r,f,t⟩,w⟩ := bad
  obtain ⟨j,G,q,g,m⟩ := J.nextRaw d e a b p f
  have cut : Trace L (add n (S (S (S (num 0))))) (image T j C) G := by
    rw [add_succ,add_succ,add_succ,add_zero]
    exact g
  obtain ⟨F,first,last⟩ := cut.split (g.okAt a q)
  have h := le_of_lt (lt_of_lt_of_le (lt_succ_self _) l)
  have hi := J.low h
  have hi' := succ_le_of_lt (lt_of_le_of_lt (twiceLe h) J.high)
  have or' := R.member a f
  have r' := g.okAt or' q
  have b' := g.okAt b q
  have z' := g.okAt o q
  have sr := J.grades.stable or' q (g.start.bound (zero_le _))
  have sy := J.grades.stable b q (g.start.bound (zero_le _))
  have eq := g.shift (A := J.level k) e.start hi o or' q t
  have neg := g.shift (A := (J.mem k).deny) e.start hi' o b q w
  have hit := J.switchMem sw first r' b' (by rw [sr]; exact J.lowerMember a u f)
    (by rw [sy]; exact v) m
  exact J.firstArg h last (first.keep z') (first.keep r') (first.keep b')
    (first.retain (A := J.level k) hi z' r' eq) hit
    (first.retain (A := (J.mem k).deny) hi' z' b' neg)

theorem switchStep (J : Tower L R g m) (d : le (S i) m) (l : le (S k) m)
    (sw : J.Switch i k n) : J.Switch (S i) (S k) (S (S (S (S (S n))))) := by
  intro C D x y e a b u v p
  have gate := J.gate d (e.starts (J.low d)) a b p
  apply (J.next l (e.ends (J.low l)) (e.keep a) (e.keep b)).mpr
  refine ⟨⟨u,v,gate.2.2⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have h := lt_of_lt_of_le (lt_succ_self _) (J.enough l)
  obtain ⟨j,G,w,path,m⟩ := e.openAt (w := (x,y)) (differs (J.mem k)) h ⟨a,b⟩ no
  have left := path.okAt a w
  have right := path.okAt b w
  have hi := J.low d
  have f := path.shift (A := J.level (S i)) e.start hi a b w p
  have fs := J.symm d (path.starts hi) left right f
  have ux : le (g (P.push j x)) (S k) := by
    rw [J.grades.stable a w (path.start.bound (zero_le _))]
    exact u
  have vy : le (g (P.push j y)) (S k) := by
    rw [J.grades.stable b w (path.start.bound (zero_le _))]
    exact v
  exact Or.elim m (J.noMismatch d l sw path left right ux vy f)
    (J.noMismatch d l sw path right left vy ux fs)

#print axioms switchStep
end Tower
end LTF.TOP3.Command.Relative
