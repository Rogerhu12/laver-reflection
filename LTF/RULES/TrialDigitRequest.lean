import LTF.RULES.TrialDigitDecision
import LTF.RULES.TrialDigitSlot

/-! The price of request i only depends on numerical labels installed
at indices strictly below i.  Each request returns at most one result
that fits in the next domain.  This allows a single numerical slot to
store the least witness of a bounded test, even on a nonstandard tuple. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (Ok beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
open LTF.TOPJOIN (Site fieldFrame)
variable {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {tall : lt (S (num 0)) H}
open LTF.TOPJOIN (AuxSlot Keeps AnySlot AuxStart)

structure Request (M : Type) [Ops M] where
  ask : (M → M → Prop) → M → M → Prop
  localAt : ∀ {A B : M → M → Prop} {i n : M},
    (∀ j, lt j i → ∀ m, A j m ↔ B j m) → ask A i n → ask B i n
  one : ∀ {A : M → M → Prop} {i n m : M}, ask A i n → ask A i m → n = m
  small : ∀ {A : M → M → Prop} {i n u : M}, ask A i n →
    (∀ j, lt j i → ∀ m, A j m → Names.Fits u m) → Names.Fits (S u) n
  express : ∀ {R : M → M → M → M → Prop}, Definable₄ R →
    Definable₄ (fun u e i n => ask (R u e) i n)

def Done (R : Request M) (A : M → M → Prop) (no : M → Prop) (i : M) :=
  (∀ j, le j i → (∃ n, A j n) ∨ no j) ∧
  (∀ n, A i n → A (nextSlot i) (S n)) ∧
  (∀ n, R.ask A i n → A (witness i) n)

def Paid (R : Request M) (pos : lt (num 0) h) (i : M)
    (w : Site L (finite g p) d) :=
  Done R (At w) (Out pos w) i

theorem postMap {R : Request M} (hr : lt (S (num 0)) H)
    (a : MapAt pos i w o)
    (aux : ∀ j, AuxSlot i j → ∀ n, At w j n → At o j n)
    (u : Paid R pos i w) : Paid R pos i o := by
  have rev (j : M) (l : le j i) (n : M) (t : At o j n) : At w j n :=
    a.reverse hr l (u.1 j l) t
  refine ⟨fun j l => a.known l (u.1 j l),?_,?_⟩
  · intro n h
    exact aux _ (.inr (.inl rfl)) _ (u.2.1 n (rev _ (le_refl _) _ h))
  intro n h
  exact aux _ (.inl rfl) _ (u.2.2 n (R.localAt (fun j l m =>
    ⟨rev j (le_of_lt l) m,a.value j (le_of_lt l) m⟩) h))

noncomputable def post (R : Request M) (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H) (i : M) :
    Test (fieldFrame L (finite g p) d) where
  holds := Paid R pos i
  stable := fun e => postMap hr (MapAt.step hr pos i e)
    (fun j _ n => (input g p pos L d j n).stable e)
  cov := fun e => postMap hr (MapAt.move hr pos i e)
    (fun j _ n => (input g p pos L d j n).cov e)

theorem postKeep (R : Request M) (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H)
    (small : lt i x) (away : ∀ j, AuxSlot i j → j ≠ x) :
    Keeps (post R L g p d pos hr i) x := by
  intro w o e
  exact postMap hr (MapAt.edit pos small e) (fun j a _ => At.keeps x (away j a) e)

def Initial (w : Site L (finite g p) d) :=
  Alias p raw d (w.point.col (num 0)) w.point.arg block (omega M) ∧
    At w origin (num 0)

noncomputable def init (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 1) h) :
    Test (fieldFrame L (finite g p) d) :=
  (Pinned.pull ((named g p d block (omegaAnchor g pos)).test L (zero_le _))).both
    (input g p (lt_trans zero_lt_one pos) L d origin (num 0))

theorem initKeep (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 1) h)
    (a : AnySlot i x) : Keeps (init L g p d pos) x := by
  intro w o e t
  change Initial w at t
  change Initial o
  refine ⟨?_,At.keeps x (startOff (.inr (.inl rfl)) a) e t.2⟩
  rw [← e.2.2.1]
  exact Alias.change t.1 e.2.2.2 (startOff (.inl rfl) a)

#print axioms post
#print axioms initKeep
end LTF.RULES.LongTrial.Number
