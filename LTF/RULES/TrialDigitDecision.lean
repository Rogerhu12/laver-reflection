import LTF.RULES.TrialDigitTest
import LTF.TOPJOIN.Schedule

/-! Decide whether each slot represents a number before asking any
question about its value. A refusal at a given index cannot become a
number on a later trial position or a transported assignment. -/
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

def At (w : Site L (finite g p) d) (i n : M) :=
  Value p raw d (w.point.col (num 0)) w.point.arg i n

def Out (pos : lt (num 0) h) (w : Site L (finite g p) d) (i : M) :=
  Denies g p pos d w.point.arg i w.point.col

def Known (pos : lt (num 0) h) (w : Site L (finite g p) d) (i : M) :=
  (∃ n, At w i n) ∨ Out pos w i

theorem At.unique (a : At w i n) (b : At w i m) : n = m :=
  Value.only g w.point.front.base w.point.valid a b

theorem Out.conflict (hr : lt (S (num 0)) H)
    (a : Out pos w i) (b : At w i n) : False :=
  Denies.exclude a (w.point.front.cut (le_of_lt hr)) w.point.valid b

theorem At.keeps (x : M) (ne : i ≠ x)
    (change : Pinned.alter (Env.edit (finite g p) d) x w o)
    (a : At w i n) : At o i n := by
  unfold At
  rw [← change.2.2.1]
  exact Alias.change a change.2.2.2 ne

theorem Out.keeps (x : M) (ne : i ≠ x)
    (change : Pinned.alter (Env.edit (finite g p) d) x w o)
    (a : Out pos w i) : Out pos o i := by
  unfold Out
  rw [← change.2.2.1]
  exact Denies.change a change.2.2.2 ne

noncomputable def input (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (L : Series T h H l) (d i n : M) :
    Test (fieldFrame L (finite g p) d) :=
  Pinned.pull ((named g p d i (betaAnchor g pos n)).test L (zero_le _))

noncomputable def refusal (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (L : Series T h H l) (hr : lt (S (num 0)) H)
    (d i : M) : Test (fieldFrame L (finite g p) d) :=
  Pinned.pull ((digit g p pos d i).deny.test L (le_of_lt hr))

theorem decideAt (hr : lt (S (num 0)) H)
    {B : Test (fieldFrame L (finite g p) d)} (pos : lt (num 0) h)
    (i : M) (path : Pinned.Step (S n) w o) (b : B w) :
    ∃ y u, Pinned.Step n y u ∧ B y ∧ Known pos y i := by
  apply Classical.byContradiction
  intro fail
  have zero := lt_trans (lt_succ_self _) hr
  have r := Pinned.reject (digit g p pos d i) L zero
  have t := Pinned.reject (digit g p pos d i).deny L hr
  exact r.branch t (P := B) (n := n)
    (fun {_ _} step h => fail ⟨_,_,step,h.1,.inl h.2⟩)
    (fun {_ _} step h => fail ⟨_,_,step,h.1,.inr h.2⟩) path b

/-- The data a forward map must preserve in order to carry every
previously chosen positive and negative numerical literal. -/
structure MapAt (pos : lt (num 0) h) (i : M)
    (w o : Site L (finite g p) d) : Prop where
  value : ∀ j, le j i → ∀ n, At w j n → At o j n
  refuse : ∀ j, le j i → Out pos w j → Out pos o j

theorem MapAt.step (hr : lt (S (num 0)) H) (pos : lt (num 0) h)
    (i : M) (e : Pinned.Step n w o) : MapAt pos i w o :=
  ⟨fun j _ m => (input g p pos L d j m).stable e,
    fun j _ => (refusal g p pos L hr d j).stable e⟩

theorem MapAt.move (hr : lt (S (num 0)) H) (pos : lt (num 0) h)
    (i : M) (e : Pinned.Move w o) : MapAt pos i w o :=
  ⟨fun j _ m => (input g p pos L d j m).cov e,
    fun j _ => (refusal g p pos L hr d j).cov e⟩

theorem distinct {a b : M} (l : lt a b) : a ≠ b := by
  rintro rfl
  exact lt_irrefl _ l

theorem MapAt.edit (pos : lt (num 0) h) (small : lt i x)
    (e : Pinned.alter (Env.edit (finite g p) d) x w o) : MapAt pos i w o :=
  ⟨fun j l _ => At.keeps x (distinct (lt_of_le_of_lt l small)) e,
    fun j l => Out.keeps x (distinct (lt_of_le_of_lt l small)) e⟩

theorem MapAt.known (a : MapAt pos i w o) (low : le j i)
    (f : Known pos w j) : Known pos o j := by
  rcases f with ⟨n,t⟩|r
  · exact .inl ⟨n,a.value _ low _ t⟩
  exact .inr (a.refuse _ low r)

theorem MapAt.reverse (a : MapAt pos i w o) (hr : lt (S (num 0)) H)
    (low : le j i) (f : Known pos w j) (t : At o j n) : At w j n := by
  rcases f with ⟨m,v⟩|r
  · rw [← At.unique (a.value _ low _ v) t]
    exact v
  exact (Out.conflict hr (a.refuse _ low r) t).elim

#print axioms decideAt
#print axioms MapAt.reverse
end LTF.RULES.LongTrial.Number
