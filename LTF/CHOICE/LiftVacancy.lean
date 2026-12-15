import LTF.CHOICE.LiftTag

/-! A vacancy observed in one quotient is certified on a smaller
prefix. Adding a gated singleton to the old name is then safe in
every quotient, including those missing that prefix. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

theorem vacancy {G : Q.Cond → Prop} (C : Q.Context G) {p : Q.Cond} (hp : G p)
    (h : ¬ Collapse.Located C.mem (C.eval n) (C.check S k)) :
    ∃ q : Q.Cond, Q.order.le q p ∧
      ∀ {H : Q.Cond → Prop} (D : Q.Context H), H q →
        ¬ Collapse.Located D.mem (D.eval n) (D.check S k) := by
  have d : Uniform r (Panel.single X) (fun D _ =>
      ¬ Collapse.Located D.mem (D.eval n) (D.eval (Q.checkName S k))) :=
    (Uniform.located ((Panel.single X).param n) ((Panel.single X).param (Q.checkName S k))).neg
  obtain ⟨R,_,_,f⟩ := d
  obtain ⟨u,m,b⟩ := (f C n).mp h
  obtain ⟨q,_,l,j⟩ := C.gen.meet hp m
  refine ⟨q,l,?_⟩
  intro H D v
  exact (f D n).mpr ⟨u,D.gen.up j v,b⟩

def Attach (r : X → X → Prop) (n z p m : X) :=
  (∀ a, r a m ↔ r a n ∨ OP r z p a) ∧
  ∀ a b, Reads r m a b ↔ Reads r n a b ∨ (a = z ∧ b = p)

theorem attachName (S : Base r) (n z p : X) : ∃ m, Attach r n z p m := by
  obtain ⟨w,o⟩ := S.rows.op z p
  obtain ⟨t,h⟩ := S.rows.two w w
  obtain ⟨m,b⟩ := S.rows.join n t
  have k (a : X) : r a m ↔ r a n ∨ OP r z p a := by
    apply (b a).trans
    apply or_congr Iff.rfl
    constructor
    · intro e
      have j := ((h a).mp e).elim id id
      rwa [j]
    intro q
    exact (h a).mpr (.inl (S.pairEq q o))
  refine ⟨m,k,?_⟩
  intro a b
  constructor
  · rintro ⟨w,m,o⟩
    rcases (k w).mp m with l|l
    · exact .inl ⟨w,l,o⟩
    exact .inr (op_unique o l)
  rintro (⟨w,m,o⟩|⟨rfl,rfl⟩)
  · exact ⟨w,(k w).mpr (.inl m),o⟩
  exact ⟨w,(k w).mpr (.inr o),o⟩

namespace Attach
variable {m z : X} {p : Q.Cond}

theorem level (h : Attach r n z p.val m) (low : Ladder.Level r t Q.base n) (e : r z t) :
    Ladder.Level r t Q.base m := by
  intro a k
  rcases (h.1 a).mp k with l|l
  · exact low a l
  exact ⟨z,p.val,e,p.property,l⟩

theorem value {G : Q.Cond → Prop} (C : Q.Context G) (h : Attach r n z p.val m)
    (x : C.Universe) : C.mem x (C.eval m) ↔ C.mem x (C.eval n) ∨ (G p ∧ C.eval z = x) := by
  rw [C.entries,C.entries]
  constructor
  · rintro ⟨v,t,a,b,c⟩
    rcases (h.2 _ _).mp b with l|⟨rfl,e⟩
    · exact .inl ⟨v,t,a,l,c⟩
    exact .inr ⟨(Subtype.ext e : t = p) ▸ a,c⟩
  rintro (⟨v,t,a,b,c⟩|⟨a,c⟩)
  · exact ⟨v,t,a,(h.2 _ _).mpr (.inl b),c⟩
  exact ⟨z,p,a,(h.2 _ _).mpr (.inr ⟨rfl,rfl⟩),c⟩

end Attach
#print axioms vacancy
#print axioms Attach.value
end LTF.CHOICE.Lift
