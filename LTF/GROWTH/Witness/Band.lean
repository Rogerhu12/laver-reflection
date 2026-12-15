import LTF.TOPNEAR.Core
import LTF.RULES.TrialDigits

/-! The arithmetic cut is supported at the initial column. Its
image contains all numerals below the new first coordinate, including
the successor of every earlier numeral. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.TOPJOIN
open LTF.TOP3.Command.Names (Ok beta)
open LTF.RULES.LongTrial.Number (betaAnchor)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
  {w o last : Site L (finite g p) d} {B : Test (fieldFrame L (finite g p) d)}
  {pos : lt (num 0) h} {A : Apparatus L g p D f}

def rangeAt (T : Table s t) (h u E j x : M) :=
  Row T h j ∧ lt (T.action j E) s ∧ ∃ n, lt n (T.action j u) ∧ x = beta n

theorem rangeDef (T : Table s t) (h u E : M) : Definable₂ (rangeAt T h u E) := by
  have eq (j x : M) : rangeAt T h u E j x ↔ Row T h j ∧
      ∃ a v n, ActionAt T j E a ∧ lt a s ∧ ActionAt T j u v ∧ lt n v ∧ x = beta n := by
    constructor
    · rintro ⟨r,t,n,l,e⟩
      exact ⟨r,_,_,n,⟨r.small,rfl⟩,t,⟨r.small,rfl⟩,l,e⟩
    rintro ⟨r,_,_,n,⟨_,rfl⟩,t,⟨_,rfl⟩,l,e⟩
    exact ⟨r,t,n,l,e⟩
  unfold Definable₂
  simp only [eq]
  unfold beta H6.Names.ord
  repeat' first
    | apply dpRow
    | apply dpActionAt
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem rangeFamily (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (base : le h u) (lo : le u v) (su : lt u s) :
    Relative.Family (slots g p) v (rangeAt T h u v) where
  defin := rangeDef T h u v
  small := by
    rintro j _ ⟨r,t,n,b,rfl⟩
    exact ⟨r,t,oldPresent g p ⟨t,Names.betaDepth (lt_of_lt_of_le b (T.act_mono lo))⟩⟩
  congr := by
    rintro j k x _ r e ⟨_,t,n,b,v⟩
    rw [e.top] at t
    rw [e.atCoord _ lo] at b
    exact ⟨r,t,n,b,v⟩
  move := by
    rintro j q k _ w c t ⟨r,z,n,l,rfl⟩
    have m := lt_of_le_of_lt (T.act_mono lo) z
    have y := lt_of_le_of_lt (T.act_mono lo) t
    rw [c.action] at y
    refine ⟨c.row w r,t,n,?_,?_⟩
    · rw [c.action]
      exact lt_of_lt_of_le l (T.act_ge (le_of_lt m) q)
    exact betaAnchor g pos n (le_trans base (T.act_ge (le_of_lt su) j))
      ⟨m,Names.betaDepth l⟩ w y

def Band (g : Graded P raw rank s) (p : Env.Finite P b) (u v y : M) :=
  (slots g p).ok v y ∧ le u v ∧
  ∀ j z, Row T h j → le (T.action j v) z → lt z s → ∀ x,
    presentIn p raw z x (P.push j y) ↔
      ∃ n, lt n (T.action j u) ∧ Full p raw z x (beta n)

theorem Band.move (b : Band g p u v y) (r : Row T h j) (l : lt (T.action j v) s) :
    Band g p (T.action j u) (T.action j v) (P.push j y) := by
  refine ⟨(slots g p).valid b.1 r l,T.act_mono b.2.1,?_⟩
  intro q z w m t x
  obtain ⟨k,c⟩ := compose T q j
  have e : le (T.action k v) z := by rw [c.action]; exact m
  rw [P.mul (oldOk g b.1) w r c (lt_of_le_of_lt e t),← c.action]
  exact b.2.2 k z (c.row w r) e t x

theorem Band.read (b : Band g p u v y) (base : le h s) (l : le v z) (t : lt z s) :
    presentIn p raw z x y ↔ ∃ n, lt n u ∧ Full p raw z x (beta n) := by
  have low := le_trans l (le_of_lt t)
  have a := b.2.2 _ z (Row.zero T base) (by rw [T.atZero low]; exact l) t x
  rwa [P.unit (oldOk g b.1),T.atZero (le_trans b.2.1 low)] at a

theorem makeBand (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (top : le (num 3) l) :
    ∃ y, Band g p (height L (num 0)) (height L (num 3)) y := by
  let a := height L (num 0)
  let u := add a (num 2)
  have limit := (L.front _ top).bound (zero_le _)
  have r : le (S u) (height L (num 3)) := by
    unfold u S
    rw [add_assoc,← num_add]
    have z := stride L (num 0) 3 (by rw [zero_add]; exact top)
    rw [zero_add] at z
    exact z
  have base : le h a := (L.front _ (zero_le _)).start
  have sm := lt_of_le_of_lt r limit
  have low : le a u := le_add_right ..
  have q := le_trans low (le_of_lt (lt_succ_self _))
  have family := rangeFamily g p pos base low (lt_of_le_of_lt q sm)
  have legal : ∀ j x, rangeAt T h a u j x → (slots g p).ok (T.action j a) x := by
    rintro j _ ⟨_,t,n,l,rfl⟩
    exact oldPresent g p ⟨lt_of_le_of_lt (T.act_mono low) t,Names.betaDepth l⟩
  obtain ⟨y,w⟩ := collectLow g family (.inr (plusTwoEq a)) (le_trans base low) sm legal
  refine ⟨y,(slots g p).extend w.1 r limit,le_trans q r,?_⟩
  intro j z row b t x
  have m := le_trans (T.act_mono r) b
  have lim := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self u))) (lt_of_le_of_lt m t)
  rw [w.fullRead row m t]
  constructor
  · rintro ⟨_,⟨_,_,n,l,rfl⟩,f⟩
    exact ⟨n,l,f⟩
  rintro ⟨n,l,f⟩
  exact ⟨_,⟨row,lim,n,l,rfl⟩,f⟩

#print axioms makeBand
end LTF.GROWTH.Witness
