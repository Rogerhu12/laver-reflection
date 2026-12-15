import LTF.DESCENT.ValueTuple

/-! Recover the operation result or a bounded witness from the
least successful test at one paid address. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {i j k x y z n m u v e a c : M}

private theorem tagClash {r s : Nat} (h : k = num r) (g : k = num s) (ne : r ≠ s) :
    False := ne (num_inj.mp (h.symm.trans g))

theorem Act.unique (p : Act k x y n) (q : Act k x y m) : n = m := by
  rcases p with ⟨r,f⟩|⟨r,f⟩|⟨r,f⟩ <;>
    rcases q with ⟨s,g⟩|⟨s,g⟩|⟨s,g⟩ <;>
    first | exact f.trans g.symm | exact (tagClash r s (by decide)).elim

private theorem actMode (p : Act k x y n) (q : Mode k c a) : False := by
  rcases p with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩ <;>
    rcases q with ⟨s,_⟩|⟨s,_⟩ <;> exact tagClash r s (by decide)

open LTF.TOP3.Command LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOPJOIN (Site)
variable {s t h H b l d : M} {T : Table s t} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s} {p : Env.Finite P b}
  {L : Series T h H l} {w : Site L (finite g p) d} {pos : lt (num 0) h}

private theorem choosePaid (paid : Paid (requests M) pos i w) (q : Task (At w) i n) :
    ∃ j, At w (witness i) j ∧ Task (At w) i j := by
  have graph : Definable₂ (At w) := app₄ (valueDef g p pos d)
    (dt_const (w.point.col (num 0))) (dt_const w.point.arg) (dt_var 0) (dt_var 1)
  obtain ⟨j,least⟩ := Task.choose graph q
  exact ⟨j,paid.2.2 j least,least.1⟩

theorem paidOp (paid : Paid (requests M) pos (op k x y) w)
    (hx : At w x n) (hy : At w y m) (act : Act k n m z) :
    At w (witness (op k x y)) z := by
  have task : Task (At w) (op k x y) z := .inl ⟨k,x,y,n,m,rfl,hx,hy,act⟩
  obtain ⟨j,val,job⟩ := choosePaid paid task
  rcases job with ⟨r,x',y',n',m',eq,bx,ay,f⟩|⟨r,x',c',e',a',v',eq,_,_,_,mode⟩
  · obtain ⟨tag,args⟩ := pair_inj eq
    obtain ⟨left,right⟩ := pair_inj args
    subst r x' y'
    have en := At.unique hx bx
    have em := At.unique hy ay
    subst n' m'
    rw [act.unique f]
    exact val
  have tag := (pair_inj eq).1
  subst r
  exact (actMode act mode).elim

theorem paidSeek (paid : Paid (requests M) pos (seek k x c e) w)
    (tu : Tuple (At w) e a) (hx : At w x v)
    (hit : ∃ i, lt i v ∧ Mode k c (pair i a)) :
    ∃ j, lt j v ∧ At w (witness (seek k x c e)) j ∧ Mode k c (pair j a) := by
  obtain ⟨i,lo,test⟩ := hit
  have task : Task (At w) (seek k x c e) i :=
    .inr ⟨k,x,c,e,a,v,rfl,hx,lo,tu,test⟩
  obtain ⟨j,val,job⟩ := choosePaid paid task
  rcases job with ⟨r,x',y',n',m',eq,_,_,act⟩|⟨r,x',c',e',a',v',eq,bx,small,tup,mode⟩
  · have tag := (pair_inj eq).1
    subst r
    exact (actMode act test).elim
  obtain ⟨tag,args⟩ := pair_inj eq
  obtain ⟨left,rest⟩ := pair_inj args
  obtain ⟨code,env⟩ := pair_inj rest
  subst r x' c' e'
  have ev := At.unique hx bx
  have ea := tupleUnique tu tup
  subst v' a'
  exact ⟨j,small,val,mode⟩

#print axioms paidOp
#print axioms paidSeek
end LTF.RULES.LongTrial.Number
