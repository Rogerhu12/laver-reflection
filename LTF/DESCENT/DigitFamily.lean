import LTF.DESCENT.DigitStamp

/-! The operation graph is represented by a single low name. It
collects pairs of the form ((βx, βy), βz) at the first positive
column, subject to the arithmetic condition on x,y,z. -/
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

open Names (Ok beta)

def Entry (g : Graded P raw rank s) (p : Env.Finite P b) (tag u a : M) :=
  ∃ x y z r, Act tag x y z ∧ Ok s u (beta x) ∧ Ok s u (beta y) ∧ Ok s u (beta z) ∧
    Graph.Ordered g p u (beta x) (beta y) r ∧ Graph.Ordered g p u r (beta z) a

theorem entryDef (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (tag : M) : Definable₂ (Entry g p tag) := by
  have od : Definable₂ (Ok s) := Names.okDef T pos
  unfold Definable₂ Entry beta H6.Names.ord
  repeat' first
    | apply app₄ (Graph.orderedDef g p)
    | apply app₄ actDef
    | apply app₂ od
    | apply dp_ex
    | apply dp_and
    | apply dt_pair
    | apply dt_mul
    | apply dt_var
    | apply dt_const

theorem Entry.ok (a : Entry g p i u x) : (slots g p).ok u x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,t⟩ := a
  exact t.ok

theorem Entry.move (a : Entry g p i u x) (pos : lt (num 0) h) (base : le h u)
    (row : Row T h j) (sm : lt (T.action j u) s) :
    Entry g p i (T.action j u) (P.push j x) := by
  obtain ⟨x,y,z,r,t,ox,oy,oz,m,n⟩ := a
  have l := T.act_ge (le_of_lt ox.1) j
  have v := m.move row sm
  have w := n.move row sm
  rw [betaAnchor g pos x base ox row sm,betaAnchor g pos y base oy row sm] at v
  rw [betaAnchor g pos z base oz row sm] at w
  exact ⟨x,y,z,_,t,⟨sm,ox.2.mono l l⟩,⟨sm,oy.2.mono l l⟩,⟨sm,oz.2.mono l l⟩,v,w⟩

def Entries (g : Graded P raw rank s) (p : Env.Finite P b) (tag u v j x : M) :=
  Row T h j ∧ lt (T.action j v) s ∧ Entry g p tag (T.action j u) x

theorem entriesDef (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (tag u v : M) : Definable₂ (Entries g p tag u v) := by
  have eq (j x : M) : Entries g p tag u v j x ↔
      ∃ a c, Row T h j ∧ ActionAt T j v a ∧ ActionAt T j u c ∧ lt a s ∧
        Entry g p tag c x := by
    constructor
    · exact fun e => ⟨_,_,e.1,⟨e.1.small,rfl⟩,⟨e.1.small,rfl⟩,e.2⟩
    rintro ⟨a,c,r,⟨_,rfl⟩,⟨_,rfl⟩,q⟩
    exact ⟨r,q⟩
  unfold Definable₂
  simp only [eq]
  repeat' first
    | apply app₂ (entryDef g p pos tag)
    | apply dpRow
    | apply dpActionAt
    | apply dp_lt
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem entriesFamily (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (tag : M) (base : le h u) (l : le u v) (sm : lt v s) :
    Relative.Family (slots g p) v (Entries g p tag u v) := by
  refine ⟨entriesDef g p pos tag u v,?_,?_,?_⟩
  · intro j x a
    exact ⟨a.1,a.2.1,(slots g p).extend a.2.2.ok (T.act_mono l) a.2.1⟩
  · intro j k x r t eq a
    refine ⟨t,?_,?_⟩
    · rw [← eq v (le_refl _)]
      exact a.2.1
    rw [← eq u l]
    exact a.2.2
  intro j q k x r c lim a
  have top := lt_of_le_of_lt (T.act_mono l) lim
  rw [c.action] at top
  refine ⟨c.row r a.1,lim,?_⟩
  rw [c.action]
  exact a.2.2.move pos (le_trans base (T.act_ge (le_of_lt (lt_of_le_of_lt l sm)) j)) r top

noncomputable def support (L : Series T h H l) := L.col (num 1) (num 0)
noncomputable def ceiling (L : Series T h H l) := L.col (num 2) (num 0)

structure Kit (L : Series T h H l) (g : Graded P raw rank s) (p : Env.Finite P b) where
  name : M → M
  rep : ∀ tag, Represents g p (ceiling L)
    (Entries g p tag (support L) (ceiling L)) (name tag)
  low : le (S (ceiling L)) (L.col (num 3) (num 0))

theorem kitExists (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (length : lt (num 3) l)
    (hr : lt (S (num 0)) H) : Nonempty (Kit L g p) := by
  have e := L.edge (num 2) (num 3) (num_lt.mpr (by decide)) (le_of_lt length)
  have q := L.edge (num 1) (num 2) (num_lt.mpr (by decide))
    (le_of_lt (lt_trans (num_lt.mpr (by decide : 2 < 3)) length))
  have low : le (S (ceiling L)) (L.col (num 3) (num 0)) :=
    succ_le_of_lt (e.before (zero_le _) (zero_le _))
  have gap : le (S (S (support L))) (ceiling L) :=
    le_trans (le_of_lt (lt_succ_self _)) (riseThree hr q)
  have sm := lt_of_le_of_lt low (e.dst.bound (zero_le _))
  have uv : le (support L) (ceiling L) := le_of_lt (q.before (zero_le _) (zero_le _))
  have get (tag : M) : ∃ y, Represents g p (ceiling L)
      (Entries g p tag (support L) (ceiling L)) y :=
    collectLow g (entriesFamily g p pos tag q.src.start uv (e.src.bound (zero_le _)))
      gap e.src.start sm (fun _ _ a => a.2.2.ok)
  exact ⟨⟨fun tag => Classical.choose (get tag),
    fun tag => Classical.choose_spec (get tag),low⟩⟩

noncomputable def kit (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (length : lt (num 3) l)
    (hr : lt (S (num 0)) H) : Kit L g p :=
  Classical.choice (kitExists L g p pos length hr)

#print axioms kitExists
end LTF.DESCENT.Digit
