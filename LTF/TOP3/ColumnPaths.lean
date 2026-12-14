import LTF.TOP3.OrbitSign
import LTF.TOP3.OrbitCoordinate

/-! Decode both ends of an arbitrary internal step using a single
time, row and assignment. Only the time changes at the second end. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X j i n x d v b : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {w z : Point L P} {e : Edit P} {atom : M → M → Prop}

theorem insideDef (c : Chain T h H l X) (p : Definable₂ P.ok) :
    Definable₄ (Inside c.series P) := by
  have eq : Inside c.series P = (fun n i j x => le (add i n) l ∧ Row T h j ∧
      ∃ u v, Coord c.series (add i n) j H u ∧ lt u s ∧
        Coord c.series i j (num 0) v ∧ P.ok v x) := by
    funext n i j x
    apply propext
    constructor
    · rintro ⟨hi,hj,z,g⟩
      exact ⟨hi,hj,_,_,⟨hj.small,rfl⟩,z,⟨hj.small,rfl⟩,g⟩
    · rintro ⟨hi,hj,_,_,⟨_,rfl⟩,z,⟨_,rfl⟩,g⟩
      exact ⟨hi,hj,z,g⟩
  rw [eq]
  unfold Definable₄ le
  repeat' first
    | apply app₄ (coordDef c)
    | apply app₂ p
    | apply dpRow
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const
    | apply dt_add

theorem Inside.ends (a : Inside L P n i j x) :
    ∃ w z : Point L P, Point.Step n w z ∧ w.time = i ∧ w.arg = x ∧
      w.col = image T j (L.col i) ∧ z.time = add i n ∧ z.arg = x ∧
      z.col = image T j (L.col (add i n)) := by
  have low := le_trans (le_add_right ..) a.1
  have small := a.2.2.1
  have start := (L.front _ low).map (L.earlier (le_add_right ..) a.1 small)
  have finish := (L.front _ a.1).map small
  have dst := P.extend a.2.2.2 (L.atMost (le_add_right ..) a.1 small)
    (finish.bound (zero_le _))
  let w : Point L P := ⟨_,i,x,low,⟨_,a.2.1,rfl⟩,start,a.2.2.2⟩
  let z : Point L P := ⟨_,add i n,x,a.1,⟨_,a.2.1,rfl⟩,finish,dst⟩
  exact ⟨w,z,⟨rfl,rfl,j,a.2.1,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Point.Step.inside (a : Point.Step n w z) :
    ∃ j, Inside L P n w.time j w.arg ∧ w.col = image T j (L.col w.time) ∧
      z.col = image T j (L.col (add w.time n)) := by
  obtain ⟨time,_,j,row,src,dst⟩ := a
  refine ⟨j,⟨by rw [← time]; exact z.bound,row,?_,?_⟩,src,by rw [← time]; exact dst⟩
  · rw [← time]
    change lt (image T j (L.col z.time) H) s
    rw [← dst]
    exact z.front.top
  · change P.ok (image T j (L.col w.time) (num 0)) w.arg
    rw [← src]
    exact w.valid

theorem endpoint (g : Good L e atom v d) (hd : lt d H) {k : M} (low : lt k d)
    (yes : Bool) :
    (∀ {w z : Point L P}, Point.Step n w z → w.arg = x →
      (if yes then (tests L P v hd k).pos z else (tests L P v hd k).neg z)) ↔
    ∀ i j, Inside L P n i j x →
      mark v (pair k (num (if yes then 0 else 1))) (addr (add i n) j x) := by
  have read (z : Point L P) (j : M) (row : Row T h j)
      (src : z.col = image T j (L.col z.time)) :
      (if yes then (tests L P v hd k).pos z else (tests L P v hd k).neg z) ↔
        mark v (pair k (num (if yes then 0 else 1))) (addr z.time j z.arg) := by
    cases yes
    · exact g.negative hd low z row src
    · exact g.pos hd low z row src
  constructor
  · intro f i j a
    obtain ⟨w,z,step,_,wa,_,zs,za,dst⟩ := a.ends
    have b := (read z j a.2.1 (by rw [zs]; exact dst)).mp (f step wa)
    rwa [zs,za] at b
  · intro f w z step wa
    obtain ⟨j,a,_,dst⟩ := step.inside
    apply (read z j a.2.1 (by rw [step.1]; exact dst)).mpr
    rw [step.1,step.2.1,wa]
    rw [wa] at a
    exact f _ _ a

#print axioms insideDef
#print axioms endpoint
end LTF.TOP3.Command
