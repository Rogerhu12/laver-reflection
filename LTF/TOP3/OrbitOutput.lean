import LTF.TOP3.OrbitSign
import LTF.TOP3.CommandPaid

/-! A positive read at time q+1 may only have a short active
prefix. Nevertheless the same row supports the whole first q
steps, starting at the image of the prescribed assignment. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l v d i x q n : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

theorem Good.shifted (g : Good L e atom v d) (hi : lt d H) (low : lt q d)
    (ok : P.ok (L.col i (num 0)) x) (len : le i l)
    (no : ¬ Neg v q (addr i (num 0) x)) :
    ∃ j, Active L P (S (depth q)) i j (P.push j x) ∧
      Pos v q (addr i j (P.push j x)) := by
  have f := L.front i len
  have a := affordable hi low
  have b := succ_le_of_lt a
  have z := Row.zero T f.base
  have t : Active L P (S (depth q)) i (num 0) x := by
    refine ⟨len,z,?_,?_⟩
    · rw [T.atZero (le_of_lt (f.bound b))]
      exact f.bound b
    rwa [T.atZero (le_of_lt (f.bound (zero_le _)))]
  apply Classical.byContradiction
  intro fail
  apply no
  apply (g.repNeg hi low t).mpr
  intro j row m yes
  obtain ⟨k,act⟩ := compose T j (num 0)
  have u := t.move b row m act
  have r : P.push j x = P.push k x := by
    have w := P.mul ok row z act ((u.front b).bound (zero_le _))
    rwa [P.unit ok] at w
  apply fail
  refine ⟨k,?_,?_⟩
  · rwa [← r]
  rw [← r]
  apply (g.rep hi low (u.cut b (le_of_lt (lt_succ_self _)))).mpr
  rw [act.image_eq]
  exact yes

def Reached (L : Series T h H l) (P : Slots T h M) (v q x : M) :=
  ∃ j, Inside L P q (num 0) j (P.push j x) ∧
    Active L P (S (depth q)) (S q) j (P.push j x) ∧
    Pos v q (addr (S q) j (P.push j x))

theorem Good.output (g : Good L e atom v d) (hi : lt d H) (low : lt q d)
    (tail : le (add n q) d) (len : le (S d) l)
    (paid : Valid (Test.top (Point.frame L P)) (tests L P v hi) n q)
    (ok : P.ok (L.col (num 0) (num 0)) x) :
    Reached L P v q x := by
  have endAt := le_trans (Wire.succMono tail) len
  rw [add_comm,← succ_add] at endAt
  have room := le_trans (le_add_right _ _) endAt
  have f := L.front (S q) room
  have keep := P.extend ok
    (le_of_lt ((L.edge _ _ (zero_lt_succ _) room).before (zero_le _) (zero_le _)))
    (f.bound (zero_le _))
  have inside : Inside L P n (S q) (num 0) x := by
    have dst := L.front _ endAt
    refine ⟨endAt,Row.zero T f.base,?_,?_⟩
    · rw [T.atZero (le_of_lt dst.top)]
      exact dst.top
    rwa [T.atZero (le_of_lt (f.bound (zero_le _)))]
  have no : ¬ Neg v q (addr (S q) (num 0) x) :=
    fun bad => ((g.listed hi).iff_valid n q).mp paid _ _ _ inside ⟨low,bad⟩
  obtain ⟨j,a,y⟩ := g.shifted hi low keep room no
  have smaller := le_of_lt (lt_succ_self q)
  have small : lt (T.action j (L.col q H)) s :=
    lt_of_le_of_lt (T.act_mono (le_of_lt ((L.edge q _ (lt_succ_self _) room).before
      (le_refl H) (succ_le_of_lt (affordable hi low))))) a.2.2.1
  have half := le_trans smaller room
  have start := L.earlier (zero_le _) half small
  have base := ((L.front (num 0) (zero_le _)).map start).bound (zero_le _)
  refine ⟨j,?_,a,y⟩
  unfold Inside
  rw [zero_add]
  exact ⟨half,a.2.1,small,P.valid ok a.2.1 base⟩

#print axioms Good.output
end LTF.TOP3.Command