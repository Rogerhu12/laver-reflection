import LTF.TOP3.MatrixFacing

/-! The zeroth view is the actual comparison index. The first guard
always accepts that very index as a challenge. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots p d) K j}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

abbrev Index (w : StateAt L P K j) (k : M) := Link (num 0) j w.2.val k

theorem indexBound {w : StateAt L P K j} (a : Index w k) : le k K :=
  Stack.liveZero.mp (a.live w.2.property)

theorem firstGate {w : StateAt L P K j} (l : le (S (num 0)) j)
    (t : Index w k) :
    ∃ u, Link (S (num 0)) j w.2.val u ∧ Gate K (num 0) u k := by
  obtain ⟨u,a⟩ := Stack.link l w.2.property
  have b := a.live w.2.property
  obtain ⟨y,q⟩ := Stack.link (zero_le _) b
  have e := t.unique w.2.property (q.join a)
  exact ⟨u,a,by rw [e]; exact gateSelf b q⟩

theorem positiveAt {Q : Relation P R}
    (g : Lines L (Env.edit p d) atom K R B v d) (l : lt c d)
    (t : ¬ Height.Nonleaf c) (h : lt R H)
    (f : Index w k)
    (r : Rep L (query p d x y Q) (atom c k))
    (a : At d b w.1.arg x u) (m : At d b w.1.arg y i) :
    Positive B v c w ↔ Q.holds (u,i) w.1.col := by
  have e := ((g.atomic w l (leafWide h t) t).1).trans (shownAt (w := w) f)
  apply e.trans
  have hit : InRow (atom c) w.1 k ↔
      (query p d x y Q).holds w.1.arg w.1.col := by
    constructor
    · rintro ⟨a,z,b,q⟩
      exact (r.test (le_of_lt h) w.1 z b).mp q
    intro yes
    obtain ⟨a,z,b⟩ := w.1.src
    exact ⟨a,z,b,(r.test (le_of_lt h) w.1 z b).mpr yes⟩
  exact hit.trans (queryAt (p := p) (Q := Q) (C := w.1.col) w.1.valid a m)

theorem negativeGate {Q : Relation P R}
    (g : Lines L (Env.edit p d) atom K R B v d) (l : lt c d)
    (t : ¬ Height.Nonleaf c) (h : lt R H)
    (f : Link (S (num 0)) j w.2.val t₀) (o : Gate K (num 0) t₀ k)
    (r : Rep L (query p d x y Q) (atom c k))
    (a : At d b w.1.arg x u) (m : At d b w.1.arg y i) :
    Negative B v c w → Q.deny.holds (u,i) w.1.col := by
  intro no
  have e := ((g.atomic w l (leafWide h t) t).2).mp no
  obtain ⟨a',b',s,n⟩ := (shownAt (w := w) f).mp e
  have e₀ := n _ o
  rw [add_zero] at e₀
  have v := succ_le_of_lt h
  exact (queryNo (p := p) (Q := Q) (w.1.front.cut v) w.1.valid a m).mp
    (((r.deny v).test v w.1 b' s).mp e₀)

theorem negativeAt {Q : Relation P R}
    (g : Lines L (Env.edit p d) atom K R B v d) (l : lt c d)
    (t : ¬ Height.Nonleaf c) (h : lt R H)
    (f : Index w k)
    (r : Rep L (query p d x y Q) (atom c k))
    (a : At d b w.1.arg x u) (m : At d b w.1.arg y i) :
    Negative B v c w → Q.deny.holds (u,i) w.1.col := by
  intro n
  obtain ⟨z,⟨v,e,_⟩,_⟩ := ((g.atomic w l (leafWide h t) t).2).mp n
  have low : le (S (num 0)) j := by rw [e]; exact le_add_right ..
  obtain ⟨y,a',b'⟩ := firstGate low f
  exact negativeGate g l t h a' b' r a m n

#print axioms positiveAt
#print axioms negativeAt
end LTF.TOP3.Command.Age.Matrix
