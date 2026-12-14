import LTF.TOP3.MatrixDomain

/-! The additional guard lets an older age count as a challenge
when it can still run the required interval. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R g : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

def Gate (K i x y : M) :=
  ∃ a g, x = pair a g ∧ Live K i y ∧ Stack.Push i a y ∧
    ∃ z, Live K i z ∧ Walk i g y z

theorem gatePair : Gate K i (pair a g) y ↔
    Live K i y ∧ Stack.Push i a y ∧ ∃ z, Live K i z ∧ Walk i g y z := by
  constructor
  · rintro ⟨w,b,p,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj p
    exact t
  exact fun t => ⟨_,_,rfl,t⟩

theorem gateBefore (p : Live K (S i) x) (q : Live K (S i) y)
    (h : Stack.Push (S i) x y) (v : Gate K i y z) : Gate K i x z := by
  obtain ⟨a,g,_,rfl,c,_⟩ := Stack.liveStep.mp p
  obtain ⟨b,r,_,rfl,d,_⟩ := Stack.liveStep.mp q
  obtain ⟨t,m⟩ := Stack.pushStep.mp h
  obtain ⟨l,f,u,e,k⟩ := gatePair.mp v
  have A := Stack.laws K i
  exact gatePair.mpr ⟨l,A.2.2.1 _ _ _ c d l t f,Stack.cut A l e k m⟩

def counter (L : Series T h H l) (e : Edit P) (R i p : M)
    (U : M → M → Prop) (x : M) :=
  Projected L e (add R i) p (U x)

def deny (L : Series T h H l) (P : Slots T h M) (K R i : M)
    (U : M → M → Prop) (x z : M) :=
  ∀ y, Gate K i x y → Denied L P (S (add R i)) (U y) z

theorem Keeps.counter (p : Keeps L P K R i U) (g : le (add R i) H) (e : Edit P) (v : M) :
    Keeps L P K R i (counter L e R i v U) := by
  intro x y f k w a b t u
  obtain ⟨z,q,hit⟩ := (((p.closed f).rep g).project e v).closed g a b t u
  exact ⟨z,q,p x y f k w z z (self q.ends g) hit⟩

theorem Keeps.deny (p : Keeps L P K R i U) (g : le (S (add R i)) H) :
    Keeps L P K R (S i) (deny L P K R i U) := by
  intro x y f k w a b t u z q
  rw [add_succ] at t
  have h := gateBefore f k w q
  obtain ⟨_,_,_,v,_⟩ := q
  have low := le_of_lt (lt_of_lt_of_le (lt_succ_self _) g)
  exact (((p.closed v).rep low).deny g).closed g a b t (u z h)

theorem Keeps.sync (p : Keeps L P K R i U)
    (d : ∀ x z, Live K i x → Admits L P (add R i) z → (V x z ↔ U x z)) :
    Keeps L P K R i V := by
  intro x y f k w a b t u
  exact (d y b k t.ends.2).mpr (p x y f k w a b t ((d x a f t.ends.1).mp u))

#print axioms Keeps.deny
#print axioms Keeps.counter
end LTF.TOP3.Command.Age.Matrix
