import LTF.RULES.TrialDigits

/-! Decisions at the numeric slots are rank-zero tests. Their
refusal uses just coordinate one and excludes every numeral, both
at the current assignment and after any further admissible action. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (Ok beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}

noncomputable def named (g : Graded P raw rank s) (p : Env.Finite P b)
    (d i : M) {y : M} (fix : Anchor P y) :
    Prefix (Env.slots (finite g p) d) (num 0) where
  holds e C := Alias p raw d (C (num 0)) e i y
  move f ok row low a := Alias.act g fix f.start a ok row low
  raise _ f _ _ l a := Alias.raise g a l f.top

noncomputable def digit (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (d i : M) :
    Prefix (Env.slots (finite g p) d) (num 0) where
  holds e C := ∃ n, Value p raw d (C (num 0)) e i n
  move := by
    rintro C e j f ok row low ⟨n,a⟩
    exact ⟨n,Alias.act g (betaAnchor g pos n) f.start a ok row low⟩
  raise := by
    rintro C D e _ f _ _ l ⟨n,a⟩
    exact ⟨n,Alias.raise g a l f.top⟩

def Denies (g : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (d e i : M) (C : M → M) :=
  (digit g p pos d i).deny.holds e C

theorem Denies.change {C : M → M} {pos : lt (num 0) h} (a : Denies g p pos d e i C)
    (off : Env.Off d b j e f) (ne : i ≠ j) : Denies g p pos d f i C := by
  rintro q row top ⟨n,x⟩
  exact a q row top ⟨n,Alias.change x (Env.Off.act (finite g p) off.symm q) ne⟩

theorem Denies.exclude {C : M → M} {pos : lt (num 0) h}
    (a : Denies g p pos d e i C) (f : Front s h (S (num 0)) C)
    (ok : Env.Good (slots g p) d b (C (num 0)) e)
    (v : Value p raw d (C (num 0)) e i n) : False :=
  (digit g p pos d i).clash f ok ⟨n,v⟩ a

theorem aliasDef (G : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (d : M) :
    Definable₄ (Alias p raw d) := by
  have od : Definable₂ (Ok s) := Names.okDef T pos
  unfold Definable₄ Alias
  repeat' first
    | apply app₂ od
    | apply Env.dpAt
    | apply (fullDef G p).dp
    | apply dp_and
    | apply dp_ex
    | apply dt_var

theorem valueDef (G : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (d : M) :
    Definable₄ (Value p raw d) := by
  unfold Definable₄ Value beta H6.Names.ord
  repeat' first
    | apply app₄ (aliasDef G p pos d)
    | apply dt_pair
    | apply dt_mul
    | apply dt_var
    | apply dt_const

#print axioms digit
#print axioms Denies.exclude
#print axioms valueDef
end LTF.RULES.LongTrial.Number
