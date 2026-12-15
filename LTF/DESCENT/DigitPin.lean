import LTF.DESCENT.DigitPiece

/-! The initial graph labels have a common birth level. A row acts on
the three fixed labels by composition, even though later coordinates
of the ambient column may change. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

variable {K : Kit L g p}

theorem tagCases (a : le i (num 2)) :
    i = num 0 ∨ i = num 1 ∨ i = num 2 := by
  rcases a with a|a
  · rw [numeral 1] at a
    rcases lt_succ.mp a with q|q
    · rw [numeral 0] at q
      exact .inl ((lt_succ.mp q).resolve_left (not_lt_zero _))
    exact .inr (.inl q)
  exact .inr (.inr a)

theorem slotNum (a : Nat) :
    graphSlot (num a : M) = pair (num (15+a)) (num 0) := by
  rw [graphSlot,← num_add]

theorem graphStart (a : le i (num 2)) : AuxStart (graphSlot i) := by
  rcases tagCases a with rfl|rfl|rfl
  · exact .inr (.inr (.inl (slotNum 0)))
  · exact .inr (.inr (.inr (.inl (slotNum 1))))
  exact .inr (.inr (.inr (.inr (slotNum 2))))

theorem Pin.later (a : Pin K w) (e : Pinned.Step n w o) : Pin K o := by
  refine ⟨e.past a.1,?_⟩
  intro i t
  rw [e.2.2]
  exact (a.2 i t).later e

theorem Pin.move (a : Pin K w) (e : Pinned.Move w o) : Pin K o := by
  obtain ⟨j,m⟩ := motion e
  have l : lt (num 3) o.point.time := by rw [m.time]; exact a.1
  have small : lt (T.action o.src (S (ceiling L))) s := lt_of_le_of_lt (T.act_mono K.low)
    (lt_trans ((o.earlier l).before (zero_le _) (zero_le _))
      (o.point.front.bound (zero_le _)))
  refine ⟨l,?_⟩
  intro i t
  have q := m.carry (a.2 i t)
  change SlotAt o (graphSlot i) (P.push j (P.push w.src (K.name i))) at q
  rw [P.mul (oldOk g (K.rep i).1) m.row w.row m.acts small] at q
  exact q

theorem Pin.keep (a : Pin K w) (e : Pinned.alter (Env.edit (finite g p) d) x w o)
    (z : AnySlot i x) : Pin K o := by
  refine ⟨by rw [← e.2.1]; exact a.1,?_⟩
  intro j t
  rw [← e.1]
  exact (a.2 j t).other e (startOff (graphStart t) z)

def pins (K : Kit L g p) (d : M) : Test (fieldFrame L (finite g p) d) where
  holds := Pin K
  stable e a := a.later e
  cov e a := a.move e

private def Stored (K : Kit L g p) (d i j e : M) :=
  ∃ x, P.push j (K.name i) = x ∧ Env.At d b e (graphSlot i) x

private theorem storedDef (K : Kit L g p) (d i : M) :
    Definable₂ (Stored K d i) := by
  unfold Definable₂ Stored
  exact dp_ex (dp_and (p.dpPush (dt_var 1) (dt_const _) (dt_var 0))
    (Env.dpAt (dt_var 2) (dt_const _) (dt_var 0)))

private theorem storedAt (K : Kit L g p) (w : Site L (finite g p) d) (i : M) :
    Stored K d i w.src w.point.arg ↔ SlotAt w (graphSlot i) (P.push w.src (K.name i)) := by
  constructor
  · rintro ⟨_,rfl,t⟩
    exact t
  exact fun t => ⟨_,rfl,t⟩

theorem pinsDef (K : Kit L g p) (d : M) : TOPJOIN.Recorded (pins K d) := by
  let F := fun a => ∃ t j e, a = addr t j e ∧ lt (num 3) t ∧
    Stored K d (num 0) j e ∧ Stored K d (num 1) j e ∧ Stored K d (num 2) j e
  refine ⟨F,?_,?_⟩
  · unfold Definable F addr
    repeat' first
      | apply app₂ (storedDef K d (num 0))
      | apply app₂ (storedDef K d (num 1))
      | apply app₂ (storedDef K d (num 2))
      | apply dp_ex
      | apply dp_and
      | apply dp_eq
      | apply dp_lt
      | apply dt_pair
      | apply dt_var
      | apply dt_const
  intro w
  have one : le (num 1 : M) (num 2) := le_of_lt (num_lt.mpr (by decide))
  constructor
  · rintro ⟨t,j,e,a,b,x,y,z⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
    refine ⟨b,?_⟩
    intro i h
    rcases tagCases h with rfl|rfl|rfl
    · exact (storedAt K w _).mp x
    · exact (storedAt K w _).mp y
    exact (storedAt K w _).mp z
  intro a
  exact ⟨_,_,_,rfl,a.1,(storedAt K w _).mpr (a.2 _ (zero_le _)),
    (storedAt K w _).mpr (a.2 _ one),(storedAt K w _).mpr (a.2 _ (le_refl _))⟩

#print axioms pinsDef
#print axioms Pin.move
end LTF.DESCENT.Digit
