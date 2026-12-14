import LTF.TOP3.MatrixBinder
import LTF.TOP3.MatrixProduce

/-! Disjointness of the two readings at any common age.
The induction uses only numerical indices and a single fixed
address. No assumption on well-formedness of a child is needed. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable (g : Lines L e atom K R B v d) (w : StateAt L P K j)

theorem Small.wide (l : Small j c) (q : le (add R j) H) : Wide R H c :=
  ⟨le_trans (add_le_add_left l.1 R) q,le_trans (add_le_add_left l.2 R) q⟩

theorem Small.flip (l : Small j (opposite a)) : Small j a := by
  have q := Rank.oppositeAt a
  exact ⟨q.2 ▸ l.2,q.1 ▸ l.1⟩

theorem Small.imp (l : Small j (arrow a b)) : Small j a ∧ Small j b := by
  have p := (Rank.arrowAt a b).1.low
  have q := (Rank.arrowAt a b).2.low
  exact ⟨⟨le_trans q.1 l.2,le_trans p.1 l.1⟩,le_trans p.2 l.1,le_trans q.2 l.2⟩

def Separate (B v j x z c : M) :=
  ∀ r s, Rank.Graph c r s → le r j → le s j →
    Earlier r j (plus B v c) x z → ¬ Earlier s j (minus B v c) x z

theorem separateDef (B v j x z : M) : Definable (Separate B v j x z) := by
  unfold Definable Separate Earlier le
  repeat' first
    | apply Rank.dpGraph
    | apply app₄ Stack.linkDef
    | apply dpPlus
    | apply dpMinus
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

include g

theorem Lines.sameRow (c : lt a d) (l : Small j a) (q : le (add R j) H)
    (row : Row T h k) (col : w.1.col = image T k (L.col w.1.time)) :
    (Positive B v a w ↔ Earlier (Rank.yes a) j (plus B v a) w.2.val
      (addr w.1.time k w.1.arg)) ∧
    (Negative B v a w ↔ Earlier (Rank.no a) j (minus B v a) w.2.val
      (addr w.1.time k w.1.arg)) := by
  have f : Link j j w.2.val w.2.val := Stack.fixed.mpr rfl
  exact ⟨showOlder (u₀ := w) (g _ c).1.1 (l.wide q).1 l.1 f row col,
    showOlder (u₀ := w) (g _ c).2.1 (l.wide q).2 l.2 f row col⟩

theorem Lines.clash (g₀ : Leaves L P atom K R d) (q : le (add R j) H)
    (h : lt a d) (l : Small j a) :
    Positive B v a w → Negative B v a w → False := by
  obtain ⟨k,row,col⟩ := w.1.src
  let z := addr w.1.time k w.1.arg
  have read := g.sameRow w h l q row col
  suffices t : Separate B v j w.2.val z a from
    fun yes no => t _ _ (Rank.value a) l.1 l.2 (read.1.mp yes) (read.2.mp no)
  let Q := fun a => lt a d → Separate B v j w.2.val z a
  have dp : Definable Q := dp_imp (dp_lt (dt_var 0) (dt_const d))
    (separateDef B v j w.2.val z)
  suffices Q a from this h
  apply strong_induction_on a dp
  intro c ih hc i r eq il rl p n
  obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value c) eq
  have s : Small j c := ⟨il,rl⟩
  have seen := g.sameRow w hc s q row col
  have yes := seen.1.mpr p
  have no := seen.2.mpr n
  have sub (a : M) (u : lt a c) (f : Small j a) (p : Positive B v a w) (n : Negative B v a w) :
      False := by
    have low := lt_trans u hc
    have t := g.sameRow w low f q row col
    exact ih a u low _ _ (Rank.value a) f.1 f.2 (t.1.mp p) (t.2.mp n)
  by_cases t : Height.Nonleaf c
  · rcases t with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · have f := g.flipped w hc (s.wide q)
      exact sub a (Height.negSmall _) s.flip (f.2.mp no) (f.1.mp yes)
    · have f := g.joined w hc (s.wide q) s
      have m := f.2.mp no
      rcases f.1.mp yes with y|y
      · exact sub a (Height.left ..) s.imp.1 m.1 y
      exact sub b (Height.right ..) s.imp.2 y m.2
    have f := g.universal w hc (s.wide q)
    rw [(Rank.universalAt i a).1] at il
    have h := le_trans (add_le_add_left il R) q
    rw [add_succ] at h
    have edge := (g a (lt_trans (Height.sub ..) hc)).2.1.counter
      (le_trans (le_of_lt (lt_succ_self _)) h) e i
    exact (edge.denied h il).clash (w := w) (f.2.mp no) (f.1.mp yes)
  have f := g.atomic w hc (s.wide q) t
  rw [(Rank.leafAt t).2,numeral 0] at rl
  have h := le_trans (add_le_add_left rl R) q
  rw [add_succ] at h
  exact ((g₀ _ hc t).denied h rl).clash (w := w) (f.1.mp yes) (f.2.mp no)

#print axioms Lines.clash
end LTF.TOP3.Command.Age.Matrix
