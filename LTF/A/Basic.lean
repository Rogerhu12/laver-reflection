import LTF.A.Subst
import LTF.A.Lists
import LTF.A.Bits
namespace LTF.A
variable {n m : Nat}

def Tm.pair (a b : Tm n) : Tm n :=
  .mul (.pow (.num 2) a) (.succ (.mul (.num 2) b))
@[simp] theorem Tm.eval_pair (ρ : Env n) (a b : Tm n) :
    (a.pair b).eval ρ = Code.cons (a.eval ρ) (b.eval ρ) := by
  simp [Tm.pair, Tm.eval, Code.cons]
@[simp] theorem Tm.sub_pair (s : Sub n m) (a b : Tm n) :
    (a.pair b).sub s = (a.sub s).pair (b.sub s) := by
  simp [Tm.pair, Tm.sub]

def Bd.or (p q : Bd n) : Bd n := .imp (.imp p .bot) q
@[simp] theorem Bd.eval_or (ρ : Env n) (p q : Bd n) :
    (p.or q).eval ρ ↔ (p.eval ρ ∨ q.eval ρ) := by
  simp only [or, eval]
  exact Classical.or_iff_not_imp_left.symm

def Bd.bit (s i : Tm n) : Bd n :=
  .ex s.succ (.ex (.pow (.num 2) i.wk)
    (.eq s.wk.wk (.add (.pair i.wk.wk (.var 1)) (.var 0))))
@[simp] theorem Bd.eval_bit (ρ : Env n) (s i : Tm n) :
    (Bd.bit s i).eval ρ ↔ HasBit (s.eval ρ) (i.eval ρ) := by
  simp [bit, eval, Tm.eval, HasBit, Code.cons]
  rfl

def Fm.iff (p q : Fm n) : Fm n := .conj (.imp p q) (.imp q p)
def Fm.neg (p : Fm n) : Fm n := .imp p .bot
def Fm.or (p q : Fm n) : Fm n := .imp p.neg q

end LTF.A
