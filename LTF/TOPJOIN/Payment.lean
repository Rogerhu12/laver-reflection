import LTF.TOPJOIN.Pricing
import LTF.TOPJOIN.Reservation

/-! A paid prefix records both kinds of witnesses along with
the original formula decision. No experiment is repeated. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
open LTF.TOP2
variable (J : Core L p d k v hd) (A : Extra L p d k v hd)

def priced (n : M) (w z : Site L p d) := Pinned.Step (mul (num 11) n) w z

noncomputable def initial := J.init.both A.init
noncomputable def pledge (i : M) := (J.post i).both (A.post i)
def voted (i : M) (w : Site L p d) :=
  pledge J A i w ∧ yes (tests L (Env.slots p d) v hd) i w.point
def refused (i : M) (w : Site L p d) :=
  pledge J A i w ∧ ask (tests L (Env.slots p d) v hd) i w.point

noncomputable def paid (i : M) : Test (fieldFrame L p d) where
  holds w := initial J A w ∧ (∀ a, lt a i → pledge J A a w) ∧
    kept (tests L (Env.slots p d) v hd) i w.point
  stable := by
    intro n w z path h
    exact ⟨(initial J A).stable path h.1,
      fun a l => (pledge J A a).stable path (h.2.1 a l),
      (prior _ i).stable (Pinned.Step.forget path) h.2.2⟩
  cov := by
    intro w z m h
    exact ⟨(initial J A).cov m h.1,
      fun a l => (pledge J A a).cov m (h.2.1 a l),
      (prior _ i).cov (Pinned.Move.forget m) h.2.2⟩

theorem paid_iff (i : M) (w : Site L p d) :
    paid J A i w ↔ Price.Prefix (initial J A).holds (voted J A) (refused J A) i w := by
  constructor
  · rintro ⟨s,t,_,h⟩
    exact ⟨s,fun a l => (h a l).imp (fun y => ⟨t a l,y⟩) (fun n => ⟨t a l,n⟩)⟩
  rintro ⟨s,t⟩
  exact ⟨s,fun a l => (t a l).elim And.left And.left,
    trivial,fun a l => (t a l).imp And.right And.right⟩

theorem paidKeeps (room : le (fresh k) d) (hi : lt i k) (tag : AnySlot i x) :
    Keeps (paid J A i) x := by
  intro w z move h
  refine ⟨⟨J.initKeep hi tag move h.1.1,A.initKeep hi tag move h.1.2⟩,?_,
    preserveAll tag hi room move h.2.2⟩
  intro a l
  have old := h.2.1 a l
  exact ⟨J.postKeep l hi tag move old.1,A.postKeep l hi tag move old.2⟩

theorem splitCost (n : M) :
    mul (num 11) (S n) = add (num 4) (add (num 6) (S (mul (num 11) n))) := by
  rw [mul_succ,add_comm _ (num 11)]
  rw [show (num 11 : M) = add (num 4) (add (num 6) (num 1)) by
    rw [← num_add,← num_add]]
  rw [add_assoc,add_assoc,add_comm (num 1)] <;> rfl

theorem ticket (g : Good L (Env.edit p d) atom v d)
    (extra : lt (S d) H) (room : le (fresh k) d) :
    Price.Branches priced (initial J A).holds (voted J A) (refused J A) k := by
  intro i hi n pos neg w z path h
  unfold priced at path
  rw [splitCost] at path
  have old := (paid_iff J A i w).mpr h
  obtain ⟨w₁,z₁,t₁,s₁,a₁⟩ := J.advance (B := paid J A i) hi
    (fun _ t => paidKeeps J A room hi (.inl t)) path old old.1.1
    (fun a l => (old.2.1 a l).1) old.2.2
  let R := (paid J A i).both (J.post i)
  have retain : ∀ x, AuxSlot i x → Keeps R x := by
    intro x tag w u move p
    exact ⟨paidKeeps J A room hi (.inr (.inl tag)) move p.1,J.postAux hi tag move p.2⟩
  obtain ⟨w₂,z₂,t₂,s₂,a₂⟩ := A.advance hi retain t₁ ⟨s₁,a₁⟩ s₁.1.2
    (fun a l => (s₁.2.1 a l).2) s₁.2.2
  have free : Keeps (R.both (A.post i)) (fresh i) := by
    intro w u move h
    exact ⟨⟨paidKeeps J A room hi (.inr (.inr rfl)) move h.1.1,
      J.postFresh hi move h.1.2⟩,A.postFresh hi move h.2⟩
  obtain ⟨w₃,z₃,t₃,s₃,b₃⟩ := decideAt g hd extra room hi free t₂ ⟨s₂,a₂⟩
  have pre := (paid_iff J A i w₃).mp s₃.1.1
  have r : pledge J A i w₃ := ⟨s₃.1.2,s₃.2⟩
  exact b₃.elim (fun yes => pos t₃ ⟨pre,r,yes⟩) (fun no => neg t₃ ⟨pre,r,no⟩)

#print axioms ticket
end LTF.TOPJOIN
