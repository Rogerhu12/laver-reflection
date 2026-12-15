import LTF.RULES.TrialDigitDecision

/-! Encode the same observations in the arithmetic address language
of the original table. This representation is also valid at the
shorter active prefixes used in a rejection. -/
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

def Seen (L : Series T h H l) (R : M → M → M → M → Prop) (a i n : M) :=
  ∃ t j e u, a = addr t j e ∧ Coord L t j (num 0) u ∧ R u e i n

theorem seenDef (c : Chain T h H l X) {R : M → M → M → M → Prop}
    (dp : Definable₄ R) :
    Definable₄ (fun a i n (_ : M) => Seen c.series R a i n) := by
  unfold Definable₄ Seen addr
  repeat' first
    | apply app₄ dp
    | apply app₄ (coordDef c)
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem atAddress {R : M → M → M → M → Prop}
    (r : Row T h j) :
    Seen L R (addr u j e) i n ↔ R (image T j (L.col u) (num 0)) e i n := by
  constructor
  · rintro ⟨u',j',e',v,h,⟨_,eq⟩,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj h
    cases eq
    exact t
  exact fun q => ⟨u,j,e,_,rfl,⟨r.small,rfl⟩,q⟩

theorem atSite {R : M → M → M → M → Prop} (w : Site L (finite g p) d) :
    Seen L R (TOPJOIN.code w) i n ↔ R (w.point.col (num 0)) w.point.arg i n := by
  rw [TOPJOIN.code,atAddress w.row,w.col]

def Refused (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d i : M) :=
  Denied L (Env.slots (finite g p) d) (S (num 0))
    (fun a => ∃ n, Seen L (Value p raw d) a i n)

theorem refusedDef (c : Chain T h H l X) (G : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (d : M) :
    Definable₂ (Refused c.series G p d) := by
  have dr : Definable₂ (Reach c.series (Env.slots (finite G p) d) (S (num 0))) :=
    app₄ (reachDef c (Env.liftFinite (finite G p) d))
      (dt_const _) (dt_var 0) (dt_var 1) (dt_const (num 0))
  unfold Definable₂ Refused Denied
  apply dp_all
  apply dp_imp (app₂ dr (dt_var 2) (dt_var 0))
  apply dp_not
  apply dp_ex
  exact app₄ (seenDef c (valueDef G p pos d)) (dt_var 1) (dt_var 2) (dt_var 0)
    (dt_const (num 0))

theorem represents (L : Series T h H l) (G : Graded P raw rank s)
    (p : Env.Finite P b) (pos : lt (num 0) h) (d i : M) :
    Rep L (digit G p pos d i) (fun a => ∃ n, Seen L (Value p raw d) a i n) := by
  intro t j e h
  exact exists_congr fun _ => atAddress h.2.1

theorem refusedAt (pos : lt (num 0) h) (hr : lt (S (num 0)) H)
    (w : Site L (finite g p) d) (i : M) :
    Refused L g p d i (TOPJOIN.code w) ↔ Out pos w i :=
  ((represents L g p pos d i).deny (le_of_lt hr)).test
    (le_of_lt hr) w.point w.row w.col

#print axioms seenDef
#print axioms refusedDef
#print axioms refusedAt
end LTF.RULES.LongTrial.Number
