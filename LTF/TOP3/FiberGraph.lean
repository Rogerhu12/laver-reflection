import LTF.TOP3.FiberLift
import LTF.TOP3.OrbitPoints
import LTF.A.DefTerm

/-! T3-R. A name is an internal pair of a height and a binary word
of exactly that width, allowing leading zeroes. On a legal row move
the word is translated in the original table and read at the new
width. The graph has a definable default outside the action domain. -/
namespace LTF.TOP3.Command.Low
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Entry Digit dpAct dpEntry)
open LTF.TOP3.Trial.Binary (Rem remainder fixed inject reduceInput bitTransport)
variable {M : Type} [Ops M] [IsPA M] {s t h p q i j k u v x y z a b w : M}


def Ok (s u x : M) :=
  lt u s ∧ ∃ i b, x = pair i b ∧ lt i u ∧ lt b (pow (num 2) i)

def Graph (s t j x y : M) :=
  ∃ i b v z w, x = pair i b ∧ lt b (pow (num 2) i) ∧ lt j (pow (num 2) s) ∧
    Act s t j i v ∧ Entry s t j b z ∧ Rem v z w ∧ y = pair v w

theorem Graph.unique (e : Graph s t j x y) (f : Graph s t j x z) : y = z := by
  obtain ⟨i,b,v,w,r,rfl,_,_,a,c,d,rfl⟩ := e
  obtain ⟨k,u,l,m,n,g,_,_,a',c',d',rfl⟩ := f
  obtain ⟨rfl,rfl⟩ := pair_inj g
  have el : v = l := Trial.uniqueAct a a'
  subst l
  have em : w = m := Digit.unique c c'
  subst m
  rw [d.unique d']

noncomputable def push (s t j x : M) : M := by
  classical
  exact if g : ∃ y, Graph s t j x y then Classical.choose g else x

theorem push_iff : push s t j x = y ↔
    Graph s t j x y ∨ (¬ (∃ z, Graph s t j x z)) ∧ x = y := by
  classical
  unfold push
  split
  · rename_i g
    have e := Classical.choose_spec g
    exact ⟨fun h => .inl (h ▸ e),fun h => e.unique (h.resolve_right (fun d => d.1 g))⟩
  · rename_i g
    exact ⟨fun h => .inr ⟨g,h⟩,fun h => (h.resolve_left (fun d => g ⟨y,d⟩)).2⟩

theorem push_eq (T : Table s t) (r : lt j (pow (num 2) s)) (c : lt i s)
    (d : lt (T.action j i) s) (l : lt b (pow (num 2) i))
    (m : Rem (T.action j i) (T.star j b) w) :
    push s t j (pair i b) = pair (T.action j i) w := by
  have e := (T.graph r _ _).mpr ⟨c,d,rfl⟩
  have f := (T.star_def r (lt_trans l (pow_lt_pow_two c)) _).mpr rfl
  exact push_iff.mpr (.inl ⟨i,b,_,_,w,rfl,l,r,e,f,m,rfl⟩)

omit [IsPA M] in
theorem ok_def (s : M) : Definable₂ (Ok s) := by
  unfold Definable₂ Ok pair S
  definable

omit [IsPA M] in
theorem graph_def (s t : M) : Definable₄ (fun j x y (_ : M) => Graph s t j x y) := by
  unfold Definable₄ Graph Rem
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply dt_mul
    | apply dt_pow
    | apply dpAct
    | apply dpEntry
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem push_def (s t : M) : Definable₄ (fun j x y (_ : M) => push s t j x = y) := by
  have e : (fun j x y (_ : M) => push s t j x = y) = (fun j x y (_ : M) =>
      Graph s t j x y ∨ (¬ (∃ z, Graph s t j x z)) ∧ x = y) := by
    funext j x y _
    exact propext push_iff
  rw [e]
  unfold Definable₄
  apply dp_or
  · exact app₄ (R := fun j x y (_ : M) => Graph s t j x y) (graph_def s t) (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 3)
  apply dp_and
  · apply dp_not
    apply dp_ex
    exact app₄ (R := fun j x y (_ : M) => Graph s t j x y) (graph_def s t) (dt_var 1) (dt_var 2) (dt_var 0) (dt_var 4)
  · exact dp_eq (dt_var 1) (dt_var 2)

#print axioms push_eq
#print axioms push_def
end LTF.TOP3.Command.Low
