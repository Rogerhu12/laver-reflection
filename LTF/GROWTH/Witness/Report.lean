import LTF.GROWTH.Witness.Select
import LTF.GROWTH.Witness.Positions
import LTF.TOPJOIN.Insert
import LTF.RULES.TrialDigits

/-! A member of a given label below the input, or a stable record
that there is none. A positive record names its predecessor too. -/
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
  {R : Ramp L x} {pos : lt (num 0) h} {A : Apparatus L g p D f}

theorem Ramp.low (R : Ramp L x) (w : Site L (finite g p) d) :
    lt x (w.point.col (num 0)) := by
  have low : le (L.col (num 0) (num 0)) (L.col w.point.time (num 0)) := by
    rcases zero_le w.point.time with l|l
    · exact le_of_lt ((L.edge _ _ l w.point.bound).before (zero_le _) (zero_le _))
    rw [← l]
    exact le_refl _
  rw [w.col]
  exact lt_of_lt_of_le (lt_of_lt_of_le R.input low)
    (T.act_ge (le_of_lt ((L.front _ w.point.bound).bound (zero_le _))) w.src)

theorem Ramp.fit (R : Ramp L x) (w : Site L (finite g p) d) (l : le n x) :
    Ok s (w.point.col (num 0)) (beta n) :=
  ⟨w.point.front.bound (zero_le _),Names.betaDepth (lt_of_le_of_lt l (R.low w))⟩

theorem Ramp.tall (R : Ramp L x) : lt (num 2) H :=
  lt_of_lt_of_le (lt_trans (num_lt.mpr (by decide : 2 < 3)) R.high) R.leH

def probe (p : Env.Finite P b) (raw : Tri M) (u n a : M) := presentIn p raw u (beta n) a

theorem probeDef (g : Graded P raw rank s) (p : Env.Finite P b) : expressed (probe p raw) := by
  unfold Expiry.expressed Definable₄ probe beta LTF.H6.Names.ord
  apply (presentDef g p).dp
  all_goals repeat' first | apply dt_pair | apply dt_var | apply dt_const


def Report (x j : M) (w : Site L (finite g p) d) :=
  ∃ a, SlotAt w j a ∧
    ((∀ n, le n x → ¬ allowed P (probe p raw) a w.point.col n) ∨
    ∃ n m, le n x ∧ Precedes m n ∧ SlotAt w (slotA (pick j)) (beta n) ∧
      SlotAt w (slotB (pick j)) (beta m) ∧ probe p raw (w.point.col (num 0)) n a ∧
      ∀ r, lt r n → ¬ allowed P (probe p raw) a w.point.col r)

theorem Report.move (R : Ramp L x) (pos : lt (num 0) h) (z : Report x j w)
    (e : Pinned.Move w o) : Report x j o := by
  obtain ⟨i,t⟩ := motion e
  obtain ⟨a,r,q⟩ := z
  have ok := oldOk g r.ok
  have pull {n : M} (f : allowed P (probe p raw) (P.push i a) o.point.col n) :
      allowed P (probe p raw) a w.point.col n :=
    allowed.pull ok (lowHigh w.point.front R.tall) t.row t.head.symm
      (.inr (congrFun t.col _).symm) f
  refine ⟨_,t.carry r,?_⟩
  rcases q with no|⟨n,m,b,v,r₁,r₂,y,no⟩
  · exact .inl (fun n l u => no n l (pull u))
  have fixed {n : M} (l : le n x) : P.push i (beta n) = beta n :=
    betaAnchor g pos n w.point.front.start (R.fit w l) t.row t.lim
  have yes := actMember g ok y t.row t.lim
  rw [fixed b] at yes
  have a₁ : SlotAt o (slotA (pick j)) (P.push i (beta n)) := t.carry r₁
  have a₂ : SlotAt o (slotB (pick j)) (P.push i (beta m)) := t.carry r₂
  rw [fixed b] at a₁
  rw [fixed (le_trans v.low b)] at a₂
  exact .inr ⟨n,m,b,v,a₁,a₂,
    by rw [t.head]; exact yes,fun r l v => no r l (pull v)⟩

theorem Report.later (R : Ramp L x) (z : Report x j w)
    (e : Pinned.Step n w o) : Report x j o := by
  obtain ⟨a,r,q⟩ := z
  have ok := oldOk g r.ok
  have pull {m : M} (f : allowed P (probe p raw) a o.point.col m) :
      allowed P (probe p raw) a w.point.col m := by
    rcases zero_le n with g|g
    · exact allowed.along (Point.forward e.forget g) R.tall ok f
    rw [← g] at e
    rw [Point.same e.forget]
    exact f
  refine ⟨a,r.later e,?_⟩
  rcases q with no|⟨n,m,b,v,r₁,r₂,y,no⟩
  · exact .inl (fun n l u => no n l (pull u))
  exact .inr ⟨n,m,b,v,r₁.later e,r₂.later e,
    extendMember g ok y (afterStep e) (o.point.front.bound (zero_le _)),
    fun r l v => no r l (pull v)⟩

theorem Report.keep (z : Report x j w) (r : Pending (pick j) i)
    (e : Pinned.alter (Env.edit (finite g p) d) i w o) : Report x j o := by
  obtain ⟨a,t,q⟩ := z
  refine ⟨a,t.other e (r.low (le_of_lt (snd_lt_pair ..))),?_⟩
  rw [← e.2.2.1]
  rcases q with no|⟨n,m,b,v,r₁,r₂,y,no⟩
  · exact .inl no
  exact .inr ⟨n,m,b,v,r₁.other e (r.hidden (by decide) (by decide)),
    r₂.other e (r.hidden (by decide) (by decide)),y,no⟩

#print axioms Report.move
#print axioms Report.keep
end LTF.GROWTH.Witness
