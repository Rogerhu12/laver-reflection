import LTF.RULES.TrialDigitRequest
import LTF.RULES.TrialDigitRecords

/-! Arithmetic formulas for the actual stamps of the schedule. The
decision at each earlier index is encoded at the same pinned address. -/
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

variable {N : Nat} {a b' c' : (Fin N → M) → M}

theorem dpSeen (c : Chain T h H l X) {R : M → M → M → M → Prop}
    (dr : Definable₄ R) (ha : DT a) (hi : DT b') (hn : DT c') :
    DP (fun e => Seen c.series R (a e) (b' e) (c' e)) :=
  app₄ (seenDef c dr) ha hi hn (dt_const (num 0))

theorem dpAsk (c : Chain T h H l X) {R : M → M → M → M → Prop}
    (dr : Definable₄ R) (D : Request M) (ha : DT a) (hi : DT b') (hn : DT c') :
    DP (fun e => D.ask (Seen c.series R (a e)) (b' e) (c' e)) := by
  have obs : Definable₄ (fun a (_ : M) i n => Seen c.series R a i n) :=
    dpSeen c dr (dt_var 0) (dt_var 2) (dt_var 3)
  exact app₄ (D.express obs) ha (dt_const (num 0)) hi hn

theorem initDef (c : Chain T h H l X) (G : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 1) h) :
    TOPJOIN.Recorded (init c.series G p d pos) := by
  have start := lt_trans zero_lt_one pos
  refine ⟨fun a => Seen c.series (Alias p raw d) a block (omega M) ∧
    Seen c.series (Value p raw d) a origin (num 0),?_,fun w => ?_⟩
  · exact dp_and (dpSeen c (aliasDef G p start d) (dt_var 0) (dt_const _) (dt_const _))
      (dpSeen c (valueDef G p start d) (dt_var 0) (dt_const _) (dt_const _))
  change _ ↔ Initial w
  exact and_congr (atSite w) (atSite w)

def doneAt (L : Series T h H l) (G : Graded P raw rank s) (p : Env.Finite P b)
    (d : M) (D : Request M) (i a : M) :=
  Done D (Seen L (Value p raw d) a) (fun j => Refused L G p d j a) i

theorem doneDef (c : Chain T h H l X) (G : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (D : Request M) :
    Definable₂ (doneAt c.series G p d D) := by
  have dv := valueDef G p pos d
  unfold Definable₂ doneAt Done nextSlot witness le S
  repeat' first
    | apply dpSeen c dv
    | apply dpAsk c dv D
    | apply app₂ (refusedDef c G p pos d)
    | apply dp_all
    | apply dp_ex
    | apply dp_and
    | apply dp_imp
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem postDef (c : Chain T h H l X) (G : Graded P raw rank s)
    (p : Env.Finite P b) (d k : M) (pos : lt (num 0) h)
    (hr : lt (S (num 0)) H) (D : Request M) :
    TOPJOIN.Indexed (post D c.series G p d pos hr) k := by
  refine ⟨_,doneDef c G p d pos D,?_⟩
  intro i _ w
  have posAt : Seen c.series (Value p raw d) (TOPJOIN.code w) = At w := by
    funext j n
    exact propext (atSite w)
  have negAt : (fun j => Refused c.series G p d j (TOPJOIN.code w)) = Out pos w := by
    funext j
    exact propext (refusedAt pos hr w j)
  unfold doneAt
  rw [posAt,negAt]
  exact Iff.rfl

#print axioms initDef
#print axioms postDef
end LTF.RULES.LongTrial.Number
