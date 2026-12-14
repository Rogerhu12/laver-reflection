import LTF.TOP3.MatrixChoiceDef

/-! One extra guard decides the pair consisting of a test and
its rejection. If the rejection holds at the end, its own rejection
fails there. In both cases compression returns a moved starting
state from which the remaining interval is still available. -/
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

def Spare (j c : M) :=
  le (S (Rank.yes c)) j ∧ le (S (Rank.no c)) j

theorem spareDef (j : M) : Definable (Spare j) := by
  have eq : Spare j = fun c => ∀ i r, Rank.Graph c i r → le (S i) j ∧ le (S r) j := by
    funext c
    exact propext ⟨by
      intro t i r h
      obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value c) h
      exact t,fun t => t _ _ (Rank.value c)⟩
  rw [eq]
  unfold Definable le S
  repeat' first
    | apply Rank.dpGraph
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem Spare.low (f : Spare j c) : Small j c :=
  ⟨le_trans (le_of_lt (lt_succ_self _)) f.1,le_trans (le_of_lt (lt_succ_self _)) f.2⟩

theorem Spare.flip (f : Spare j (opposite a)) : Spare j a := by
  have p := (Rank.oppositeAt a)
  unfold Spare at f
  rw [p.1,p.2] at f
  exact ⟨f.2,f.1⟩

theorem Spare.parts (f : Spare j (arrow a b)) : Spare j a ∧ Spare j b := by
  have p := (Rank.arrowAt a b).1.low
  have q := (Rank.arrowAt a b).2.low
  exact ⟨⟨le_trans (Wire.succMono q.1) f.2,le_trans (Wire.succMono p.1) f.1⟩,
    le_trans (Wire.succMono p.2) f.1,le_trans (Wire.succMono q.2) f.2⟩

theorem Keeps.decideAt (p : Keeps L P K R i U) (q : le (add R j) H)
    (l : le (S (S i)) j) (e : (Space L P K j).Step (S n) w z) :
    ∃ u v, Further R w u ∧ (Space L P K j).Step n u v ∧
      (Shown i U u ∨ Shown (S i) (Matrix.deny L P K R i U) u) := by
  have l₁ := le_trans (le_of_lt (lt_succ_self _)) l
  have b := le_trans (add_le_add_left l₁ R) q
  have b' := le_trans (add_le_add_left l R) q
  rw [add_succ] at b b'
  by_cases h : Shown (S i) (Matrix.deny L P K R i U) z
  · have a := (p.deny b).denied b' l
    have no := a.clash (w := z) h
    obtain ⟨u,v,x,y,d,t,f,g,r⟩ :=
      a.shorten (n := n) (m := n) (w := w.1) (z := z.1) (x := w.2) (y := z.2) e.1 e.2 no
    exact ⟨(u,x),(v,y),Further.move q ⟨d,f⟩,⟨t,g⟩,Or.inr r⟩
  obtain ⟨u,v,x,y,d,t,f,g,r⟩ := (p.denied b l₁).shorten
    (n := n) (m := n) (w := w.1) (z := z.1) (x := w.2) (y := z.2) e.1 e.2 h
  exact ⟨(u,x),(v,y),Further.move q ⟨d,f⟩,⟨t,g⟩,Or.inl r⟩

#print axioms Keeps.decideAt
end LTF.TOP3.Command.Age.Matrix
