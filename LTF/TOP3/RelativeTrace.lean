import LTF.TOP3.Relative
import LTF.TOP3.OrbitReject

/-! A trace retains the actual two columns, allowing a different
number of labels at intermediate stages of a proof. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

structure Trace (L : Series T h H l) (n : M) (C D : M → M) : Prop where
  start : Front s h H C
  stop : Front s h H D
  source : ∃ i j, Row T h j ∧ le (add i n) l ∧
    C = image T j (L.col i) ∧ D = image T j (L.col (add i n))

namespace Trace

theorem ofStep {Q : Slots T h X} {u v : Point L Q} (t : Point.Step n u v) :
    Trace L n u.col v.col := by
  obtain ⟨e,_,j,w,a,b⟩ := t
  exact ⟨u.front,v.front,_,_,w,by rw [← e]; exact v.bound,a,by rw [← e]; exact b⟩

theorem realize {P : Slots T h X} {x : X} (e : Trace L n C D) (o : P.ok (C (num 0)) x) :
    ∃ u v : Point L P, Point.Step n u v ∧ u.col = C ∧ v.col = D ∧ u.arg = x ∧ v.arg = x := by
  obtain ⟨i,j,p,k,c,d⟩ := e.source
  have hi := le_trans (le_add_right i n) k
  have m : le (C (num 0)) (D (num 0)) := by
    have top := e.stop.top
    rw [d] at top
    rw [c,d]
    exact L.atMost (le_add_right i n) k top
  exact ⟨⟨C,i,x,hi,⟨j,p,c⟩,e.start,o⟩,
    ⟨D,_,x,k,⟨j,p,d⟩,e.stop,P.extend o m (e.stop.bound (zero_le _))⟩,
    ⟨rfl,rfl,j,p,c,d⟩,rfl,rfl,rfl,rfl⟩

theorem keep (e : Trace L n C D) (o : P.ok (C (num 0)) x) : P.ok (D (num 0)) x := by
  obtain ⟨_,v,_,_,rfl,_,rfl⟩ := e.realize o
  exact v.valid

theorem forward (e : Trace L (S n) C D) : Edge T h H C D := by
  obtain ⟨i,j,_,k,c,d⟩ := e.source
  have top := e.stop.top
  rw [d] at top
  rw [c,d]
  exact (L.edge _ _ (lt_add_of_pos_right _ (zero_lt_succ _)) k).map top

theorem carry {Q : Slots T h X} {w : X} (e : Trace L n C D) (A : Prefix Q r)
    (k : le r H) (ok : Q.ok (C (num 0)) w) (v : A.holds w C) : A.holds w D := by
  rcases zero_or_succ n with z|⟨u,rfl⟩
  · obtain ⟨i,j,_,_,a,b⟩ := e.source
    rw [z,add_zero] at b
    rwa [b,← a]
  exact A.along k e.forward ok v

/-- Failure of rejection at the endpoint gives an actual shorter
trace with the specified predicate at its initial column. -/
theorem openAt (e : Trace L (S n) C D) {Q : Slots T h X} {w : X}
    (A : Prefix Q r) (k : lt r H) (ok : Q.ok (C (num 0)) w)
    (no : ¬ A.deny.holds w D) :
    ∃ j G, Row T h j ∧ Trace L n (image T j C) G ∧
      A.holds (Q.push j w) (image T j C) := by
  have h : ∃ j, Row T h j ∧ lt (T.action j (D (S r))) s ∧
      A.holds (Q.push j w) (image T j D) := by
    apply Classical.byContradiction
    exact fun g => no (fun j t m u => g ⟨j,t,m,u⟩)
  obtain ⟨j,p,m,t⟩ := h
  obtain ⟨u,v,s,c,d,a,b⟩ := e.realize ok
  obtain ⟨f,first,last⟩ := Point.splitEnd s
  rw [← d] at m t
  obtain ⟨y,z,⟨q,l,co,ar⟩,path,equal,g⟩ := Point.compress s first last k p m
  rw [c] at co
  rw [a] at ar
  refine ⟨q,z.col,l,by rw [← co]; exact ofStep path,?_⟩
  rw [← co,← ar,g,b]
  have v' := ((v.front.cut (succ_le_of_lt k)).map m).cut (le_of_lt (lt_succ_self _))
  have v₀ := Q.valid v.valid p (v'.bound (zero_le _))
  rw [b] at v₀
  exact A.congr v' (y.front.cut (le_of_lt k)) v₀ (fun i h => (equal i h).symm) t

end Trace
#print axioms Trace.openAt
end LTF.TOP3.Command.Relative
