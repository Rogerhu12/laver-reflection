import LTF.TOP3.OrbitColumns

/-! A world is an image of a column in the trial, carrying one tuple.
Time extension uses the same row on the old and new columns. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)

variable {M X : Type} [Ops M] [IsPA M] {s t h H l : M} {T : Table s t}

structure Series (T : Table s t) (h H l : M) where
  col : M → M → M
  front : ∀ i, le i l → Front s h H (col i)
  edge : ∀ i k, lt i k → le k l → Edge T h H (col i) (col k)

structure Slots (T : Table s t) (h : M) (X : Type) where
  ok : M → X → Prop
  push : M → X → X
  extend : ∀ {u v x}, ok u x → le u v → lt v s → ok v x
  valid : ∀ {u x j}, ok u x → Row T h j → lt (T.action j u) s → ok (T.action j u) (push j x)
  unit : ∀ {u x}, ok u x → push (num 0) x = x
  mul : ∀ {u x p q j}, ok u x → Row T h p → Row T h q →
    Compose T p q j → lt (T.action j u) s → push p (push q x) = push j x
  fixed : ∀ {u x j}, ok u x → Row T u j → push j x = x

variable {D : Series T h H l} {P : Slots T h X} {j n m i k : M}

theorem Series.earlier (D : Series T h H l) (b : le i k) (a : le k l)
    (e : lt (T.action j (D.col k H)) s) : lt (T.action j (D.col i H)) s := by
  rcases b with b|rfl
  · exact lt_of_le_of_lt (T.act_mono (le_of_lt
      ((D.edge i k b a).before (le_refl _) (le_refl _)))) e
  · exact e

theorem Series.atMost (D : Series T h H l) (b : le i k) (a : le k l)
    (e : lt (T.action j (D.col k H)) s) :
    le (T.action j (D.col i (num 0))) (T.action j (D.col k (num 0))) := by
  rcases b with b|rfl
  · exact le_of_lt (((D.edge i k b a).map e).before (zero_le _) (zero_le _))
  · exact le_refl _

structure Point (D : Series T h H l) (P : Slots T h X) where
  col : M → M
  time : M
  arg : X
  bound : le time l
  src : ∃ j, Row T h j ∧ col = image T j (D.col time)
  front : Front s h H col
  valid : P.ok (col (num 0)) arg

namespace Point
variable {w v : Point D P}

def Step (n : M) (w v : Point D P) :=
  v.time = add w.time n ∧ v.arg = w.arg ∧ ∃ j, Row T h j ∧
    w.col = image T j (D.col w.time) ∧ v.col = image T j (D.col v.time)

def Move (w v : Point D P) :=
  ∃ j, Row T h j ∧ v.col = image T j w.col ∧ v.arg = P.push j w.arg

theorem split (e : Step (add n m) w v) : ∃ u, Step n w u ∧ Step m u v := by
  obtain ⟨time,arg,j,hj,src,dst⟩ := e
  let i := add w.time n
  have ti : v.time = add i m := time.trans (add_assoc ..).symm
  have bound : le i v.time := by rw [ti]; exact le_add_right _ _
  have b := le_trans bound v.bound
  have small : lt (T.action j (D.col v.time H)) s := by
    change lt (image T j (D.col v.time) H) s
    rw [← dst]
    exact v.front.top
  have atI := (D.front i b).map (D.earlier bound v.bound small)
  have val : P.ok (image T j (D.col i) (num 0)) w.arg := by
    have start := w.valid
    rw [src] at start
    exact P.extend start (D.atMost (j := j) (le_add_right _ _) b atI.top) (atI.bound (zero_le _))
  let u : Point D P := ⟨_,i,w.arg,b,⟨_,hj,rfl⟩,atI,val⟩
  exact ⟨u,⟨rfl,rfl,_,hj,src,rfl⟩,ti,arg,_,hj,rfl,dst⟩

def frame (D : Series T h H l) (P : Slots T h X) : Frame M (Point D P) where
  Step := Step
  Move := Move
  refl w := by
    obtain ⟨j,hj,src⟩ := w.src
    exact ⟨(add_zero _).symm,rfl,j,hj,src,src⟩
  split := split

theorem forward (e : Step n w v) (pos : lt (num 0) n) : Edge T h H w.col v.col := by
  obtain ⟨time,_,j,_,src,dst⟩ := e
  have lt' : lt w.time v.time := by rw [time]; exact lt_add_of_pos_right _ pos
  have b := v.front.top
  rw [src,dst]
  rw [dst] at b
  exact (D.edge _ _ lt' v.bound).map b

theorem same (e : Step (num 0) w v) : w.col = v.col := by
  obtain ⟨time,_,_,_,src,dst⟩ := e
  rw [add_zero] at time
  rw [src,dst,time]

theorem translate (w : Point D P) (hj : Row T h j) (small : lt (T.action j (w.col H)) s) :
    ∃ v, Move w v ∧ v.time = w.time ∧ v.col = image T j w.col ∧ v.arg = P.push j w.arg := by
  obtain ⟨a,ha,src⟩ := w.src
  obtain ⟨b,c⟩ := compose T j a
  have new : image T j w.col = image T b (D.col w.time) := by rw [c.image_eq,src]
  have f := w.front.map small
  let v : Point D P := ⟨_,w.time,P.push j w.arg,w.bound,⟨_,c.row hj ha,new⟩,f,
    P.valid w.valid hj (f.bound (zero_le _))⟩
  exact ⟨v,⟨j,hj,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- The unshifted column supports the entire suffix requested by n. -/
theorem start (D : Series T h H l) (P : Slots T h X) {x : X}
    (a : P.ok (D.col (num 0) (num 0)) x) (b : le n l) :
    ∃ w v, (frame D P).Step n w v ∧ w.time = num 0 ∧ w.arg = x ∧
      ∀ k, le k H → w.col k = D.col (num 0) k := by
  have src := D.front (num 0) (zero_le _)
  have hj := Row.zero T src.base
  have atIndex (i : M) (g : le i l) : Front s h H (image T (num 0) (D.col i)) :=
    (D.front i g).map (by rw [T.atZero (le_of_lt (D.front i g).top)]; exact (D.front i g).top)
  have f := atIndex (num 0) (zero_le _)
  have af : P.ok (image T (num 0) (D.col (num 0)) (num 0)) x := by
    unfold image
    rw [T.atZero (le_of_lt (src.bound (zero_le _)))]
    exact a
  have dst := atIndex n b
  have endX := P.extend af (D.atMost (j := num 0) (zero_le _) b dst.top) (dst.bound (zero_le _))
  let w : Point D P := ⟨_,num 0,x,zero_le _,⟨_,hj,rfl⟩,f,af⟩
  let v : Point D P := ⟨_,n,x,b,⟨_,hj,rfl⟩,dst,endX⟩
  exact ⟨w,v,⟨(zero_add _).symm,rfl,_,hj,rfl,rfl⟩,rfl,rfl,
    fun k h => T.atZero (le_of_lt (src.bound h))⟩

end Point
#print axioms Point.start
end LTF.TOP3.Command
