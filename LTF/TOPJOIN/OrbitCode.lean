import LTF.TOPJOIN.Segments

/-! Arithmetic descriptions of all intermediate levels. They are
used to induct on internal indices without recursing externally over
objects in the selected structure. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f} {e' : M}
open LTF.E.Coded.PAQuery (Digit)

theorem stageSucc (i : M) : stage (S i) 3 = add (stage i 3) (num 3) := by
  rw [stage,stage,mul_succ]

theorem stageZero : stage (num 0 : M) 3 = num 3 := by
  rw [stage,mul_zero,zero_add]

theorem stageLimit (a : Seed R o) (t : le i D) :
    lt (stage i 3) o.point.time :=
  lt_of_lt_of_le (lt_of_le_of_lt
    (add_le_add_right (mul_le_mul_left t (num 3)) (num 3))
    (stageLt D (by decide : 3 < 20))) a.1

def HeadAt (w : Site c.series (finite g p) d) (i u : M) :=
  ∃ x y, Digit (pow s (S H)) X (stage i 3) x ∧ Digit s x (num 0) y ∧
    ActionAt T w.src y u

theorem headAtDef (o : Site c.series (finite g p) d) :
    Definable₂ (HeadAt o) := by
  unfold Definable₂ HeadAt stage
  repeat' first
    | apply dpDigitAt
    | apply dpActionAt
    | apply dp_ex
    | apply dp_and
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem headAt_iff (o : Site c.series (finite g p) d) (l : le (stage i 3) l) :
    HeadAt o i u ↔ o.atTime (stage i 3) (num 0) = u := by
  constructor
  · rintro ⟨x,y,a,b,m⟩
    change T.action o.src (track s H X (stage i 3) (num 0)) = u
    unfold track block
    rw [read_eq a,read_eq b]
    exact m.2
  intro h
  obtain ⟨a,b,_⟩ := c.atIndex l
  exact ⟨_,_,a,b _ (zero_le _),o.row.small,h⟩

def SavedAt (w : Site c.series (finite g p) d) (i x : M) :=
  ∃ y u, Env.At d b w.point.arg x y ∧ HeadAt w i u ∧ (slots g p).ok u y

theorem savedAtDef (o : Site c.series (finite g p) d) :
    Definable₂ (SavedAt o) := by
  unfold Definable₂ SavedAt
  repeat' first
    | apply app₂ (headAtDef o)
    | apply app₂ (finite g p).dom
    | apply Env.dpAt
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem savedAt_iff (a : Seed R o) (t : le i D) :
    SavedAt o i x ↔ ∃ y, SlotAt o x y ∧
    (slots g p).ok (o.atTime (stage i 3) (num 0)) y := by
  have b := le_trans (le_of_lt (stageLimit a t)) o.point.bound
  unfold SavedAt
  constructor
  · rintro ⟨y,u,m,e,p⟩
    rw [← (headAt_iff o b).mp e] at p
    exact ⟨y,m,p⟩
  rintro ⟨y,m,p⟩
  exact ⟨y,_,m,(headAt_iff o b).mpr rfl,p⟩

#print axioms savedAtDef
end LTF.TOPJOIN
