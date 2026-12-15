import LTF.TOP3.MatrixDecide

/-! Extending the choice principle from a test and its rejection
to all three constructors. The two children of an implication
are handled consecutively on one continuation. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {w z o : StateAt L P K j} {X : M}

variable (g : Lines L e atom K R B v d)
include g

theorem Lines.leafChoice (q : le (add R j) H) (l : lt c d) (u : Spare j c)
    (h : ¬ Height.Nonleaf c) (f : Leaves L P atom K R d) : Choice L P K j R B v c := by
  intro n w z edge
  rw [depthLeaf h,numeral 0,succ_add,zero_add] at edge
  have a := u.2
  rw [(Rank.leafAt h).2,numeral 0] at a
  obtain ⟨o,t,m,p,b⟩ := (f c l h).decideAt q a edge
  have x := g.atomic o l (u.low.wide q) h
  exact ⟨o,t,m,p,b.imp x.1.mpr x.2.mpr⟩

theorem Lines.quantChoice (q : le (add R j) H) (l : lt (quant i c) d) (u : Spare j (quant i c)) :
    Choice L P K j R B v (quant i c) := by
  intro n w z edge
  rw [depthAll,succ_add] at edge
  have l₁ : le (S n) (S (add (S (depth c)) n)) := Wire.succMono (le_add_left ..)
  obtain ⟨y,s,_⟩ := Frame.cut edge l₁
  have a := u.1
  rw [(Rank.universalAt i c).1] at a
  have e₀ := g c (lt_trans (Height.sub ..) l)
  have low := (u.low.wide q).2
  rw [(Rank.universalAt i c).2] at low
  obtain ⟨o,t,m,p,b⟩ := (e₀.2.1.counter low e i).decideAt q a s
  have x := g.universal o l (u.low.wide q)
  exact ⟨o,t,m,p,Or.elim b (fun v => .inr (x.2.mpr v)) (fun v => .inl (x.1.mpr v))⟩

theorem Lines.flipChoice (q : le (add R j) H) (l : lt (opposite a) d) (u : Spare j (opposite a))
    (f : Choice L P K j R B v a) : Choice L P K j R B v (opposite a) := by
  intro n w z edge
  rw [depthNeg,succ_add] at edge
  obtain ⟨y,s,_⟩ := Frame.cut edge (le_of_lt (lt_succ_self _))
  obtain ⟨o,t,m,p,b⟩ := f n w y s
  have x := g.flipped o l (u.low.wide q)
  exact ⟨o,t,m,p,Or.elim b (fun v => .inr (x.2.mpr v)) (fun v => .inl (x.1.mpr v))⟩

theorem Lines.impChoice (q : le (add R j) H) (l : lt (arrow a b) d) (u : Spare j (arrow a b))
    (f : Choice L P K j R B v a) (k : Choice L P K j R B v b) :
    Choice L P K j R B v (arrow a b) := by
  intro n w z edge
  rw [depthImp,succ_add,succ_add,add_assoc] at edge
  obtain ⟨y,s,_⟩ := Frame.cut edge (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
  obtain ⟨o,t,m,p,r⟩ := f (add (depth b) n) w y s
  obtain ⟨x,z',a₀,b₀,r'⟩ := k n o t p
  have left := g a (lt_trans (Height.left ..) l)
  have h := g.joined x l (u.low.wide q) u.low
  refine ⟨x,z',m.trans a₀,b₀,?_⟩
  rcases r with yes|no
  · rcases r' with y|n
    · exact .inl (h.1.mpr (.inr y))
    exact .inr (h.2.mpr ⟨a₀.carry q left.1.1 u.low.imp.1.1 yes,n⟩)
  exact .inl (h.1.mpr (.inl (a₀.carry q left.2.1 u.low.imp.1.2 no)))

#print axioms Lines.impChoice
end LTF.TOP3.Command.Age.Matrix
