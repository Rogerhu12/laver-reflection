import LTF.TOP2.BranchDigit
import LTF.TOP2.BranchGuard

/-!
# Successor on the dynamic observation clock

The predecessor need only agree with a numeral at the current
membership index. To change the target of membership we pass to
the lowest guard and use an actual row image. For equality we
compose the two comparisons along the physical two-step trace.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri slots finite atOld atFixed installOld oldPresent)
open Relative (Look Scale Trace spanSize)
open Names (holds beta omega succTest nextPoint closure basePoint inductiveSet)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n m v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w u o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}

private theorem includeNext {C : M → M}
    (a : Names.Ok s (C (num 0)) (beta n))
    (next : Names.Ok s (C (num 0)) (beta (S n)))
    (h : (J.mem q).holds (x,beta n) C) : (J.mem q).holds (x,beta (S n)) C := by
  obtain ⟨z,hit,same⟩ := h
  obtain ⟨ok,mem⟩ := (g.base.entry a z).mp hit
  exact ⟨z,(g.base.entry next z).mpr ⟨ok,(H6.History.successor n z).mpr (.inl mem)⟩,same⟩

private theorem splitNext {C : M → M}
    (a : Names.Ok s (C (num 0)) (beta n))
    (next : Names.Ok s (C (num 0)) (beta (S n)))
    (h : (J.mem q).holds (x,beta (S n)) C) :
    (J.mem q).holds (x,beta n) C ∨ (J.level q).holds (x,beta n) C := by
  obtain ⟨z,hit,same⟩ := h
  obtain ⟨ok,mem⟩ := (g.base.entry next z).mp hit
  rcases (H6.History.successor n z).mp mem with prior|e
  · exact .inl ⟨z,(g.base.entry a z).mpr ⟨ok,prior⟩,same⟩
  rw [e] at same
  exact .inr same

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include bk f

private theorem rejectImage {τ : Dial K}
    (lo : lt (holds r j) d) (view : Face w τ)
    (a : At d b w.1.arg r x) (e : At d b w.1.arg j y)
    (no : Negative B v (holds r j) w) {C : M → M}
    (row : Row T h i) (tr : Trace c.series m (image T i w.1.col) C)
    (yes : (J.mem τ.bound).holds ((slots g p).push i x,(slots g p).push i y)
      (image T i w.1.col)) : False := by
  have low := le_trans (bound_le τ) τ.base.property
  have test := (firstTest τ τ.bound).mpr ⟨bound_le τ,le_refl _⟩
  have no' := negativeGate (w := w) f lo (notNode (by decide : 1 < 2) _ _)
    J.high view test (bk.memRep (finite g p) low d r j) a e no
  exact no' i row (tr.start.bound (succ_le_of_lt J.high)) yes

private theorem rejectPrior {τ : Dial K}
    (lo : lt (holds r j) d) (view : Face w τ) (room : lt τ.bound τ.base.val)
    (a : At d b w.1.arg r x) (e : At d b w.1.arg j y)
    (old : Names.Ok s (w.1.col (num 0)) (beta n))
    (eq : (J.level τ.base.val).holds (y,beta n) w.1.col)
    (step : Trace c.series (S m) w.1.col o.1.col)
    (yes : (J.mem τ.base.val).holds (x,beta n) w.1.col)
    (no : Negative B v (holds r j) w) : False := by
  have low := Scale.under τ.base
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have known := oldPresent g p old
  have seen := step.starts (J.low low)
  have rev := J.symm low seen (good.ok e) known eq
  have smaller := J.restrictMem low (bound_le τ) seen (good.ok a) known yes
  obtain ⟨i,C,row,tr,hit⟩ := J.rightArg low room step (good.ok a) known (good.ok e) rev smaller
  exact rejectImage (w := w) bk f lo view a e no row tr hit

private theorem rejectNext {τ : Dial K}
    (pos : lt (num 0) h) (lo : lt (holds r k) d) (view : Face w τ)
    (room : lt τ.bound τ.base.val)
    (a : At d b w.1.arg r x) (e : At d b w.1.arg j y)
    (old : Names.Ok s (w.1.col (num 0)) (beta n)) (next : atOld w.1 k (beta (S n)))
    (eq : (J.level τ.base.val).holds (y,beta n) w.1.col)
    (step : Trace c.series (S m) w.1.col o.1.col)
    (yes : (J.mem τ.base.val).holds (x,y) w.1.col)
    (no : Negative B v (holds r k) w) : False := by
  have low := Scale.under τ.base
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have known := oldPresent g p old
  have seen := step.starts (J.low low)
  have smaller := J.restrictMem low (bound_le τ) seen (good.ok a) (good.ok e) yes
  obtain ⟨i,C,row,tr,hit⟩ := J.rightArg low room step (good.ok a) (good.ok e) known eq smaller
  apply rejectImage (w := w) bk f lo view a next.1 no row tr
  have sm := tr.start.bound (zero_le _)
  have hs := lt_of_le_of_lt w.1.front.start old.1
  have mono := T.act_ge (le_of_lt old.1) i
  have fixed {z : M} (hz : Names.Ok s (w.1.col (num 0)) (beta z)) :
      (slots g p).push i (beta z) = beta z :=
    (g.base.step hz row sm).trans (Names.betaPush pos hs row z)
  rw [fixed old] at hit
  rw [fixed next.2]
  exact includeNext (J := J) ⟨sm,old.2.mono mono mono⟩
    ⟨sm,next.2.2.mono mono mono⟩ hit

include hi in
theorem Book.succAgainst (pos : lt (num 0) h) (lo : lt (succTest j k r) d)
    (digit : Digit J w j n) (next : atOld w.1 k (beta (S n)))
    (step : (Space c.series (Env.slots (finite g p) d) K (S (peak d))).Step (S (S m)) w o)
    (no : Negative B v (succTest j k r) w) : False := by
  obtain ⟨τ,view,room⟩ := margin (d := d) step
  have tr := Trace.ofStep step.1
  have low := Scale.under τ.base
  have seen := tr.starts (J.low low)
  have l := iffLow lo
  have q := disjLow l.2
  have good : Env.Good (slots g p) d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨x,a⟩ := good.get (namesLow q.2).1
  obtain ⟨old,y,e,h⟩ := digit
  have known := oldPresent g p old
  have eq := h _ view.index
  have mem := bk.memHere (w := w) f l.1 view.index a next.1
  have alt := f.disjunction hi w l.2
  rcases f.failedIff hi w lo no with ⟨yes,neg⟩|⟨yes,neg⟩
  · have bad := alt.2.mp neg
    rcases splitNext (J := J) old next.2 (mem.mp yes) with prior|same
    · exact rejectPrior (w := w) (o := o) bk f q.1 view room a e old eq tr prior bad.1
    have back := J.symm low seen (good.ok e) known eq
    have chain := J.after low tr (good.ok a) known (good.ok e) same back
    have floor := succ_le_of_lt room
    have denied := bk.atFloor (w := w) f q.2 view a e bad.2 tr
    have ox := tr.keep (good.ok a)
    have oy := tr.keep (good.ok e)
    exact (J.level (S τ.bound)).clash (x := (x,y))
      (tr.stop.cut (J.forbid (le_trans floor low))) ⟨ox,oy⟩
      (J.restrict low floor (tr.ends (J.low low)) ox oy chain) denied
  rcases alt.1.mp yes with prior|same
  · exact rejectNext (w := w) (o := o) bk f pos l.1 view room a e old next eq tr
      ((bk.memHere (w := w) f q.1 view.index a e).mp prior) neg
  have high := Scale.incLe τ.base.property
  have xy := J.restrict high (le_of_lt (lt_succ_self _)) (tr.starts (J.low high))
    (good.ok a) (good.ok e) ((bk.eqHere (w := w) f q.2 view.index a e).mp same)
  have chain := J.after low tr (good.ok a) (good.ok e) known xy eq
  have mono := le_of_lt (tr.forward.before (zero_le _) (zero_le _))
  have last := next.later step.1
  have edge := (g.base.entry last.2 (beta n)).mpr
    ⟨⟨o.1.front.bound (zero_le _),old.2.mono mono mono⟩,
      (H6.History.successor n _).mpr (.inr rfl)⟩
  exact (J.mem τ.base.val).clash (x := (x,beta (S n)))
    (tr.stop.cut (J.forbid low)) ⟨tr.keep (good.ok a),tr.keep (good.ok next.1)⟩
    ⟨beta n,edge,chain⟩ (bk.memNo (w := w) f l.1 view.index a next.1 neg tr)

#print axioms Book.succAgainst
end LTF.TOP3.Command.Age.Matrix
