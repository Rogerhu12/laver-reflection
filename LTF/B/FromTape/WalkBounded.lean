import LTF.B.FromTape.WalkScope
import LTF.B.FromTape.WalkBind

/-! Close both bounded rows. The outer witness belongs to the
bound term. Only the inner variable extends the arithmetic
environment, with its natural guard at the next available slot. -/
namespace LTF.B.FromTape.Witness.Walk.Bounded
open LTF.A.Model
open Source (member impS allS andS exS)
open Fresh (Shift)
open Translate (high guardAt univAt existAt)
open Translate.Graph (natZ univ exist)
open Natural (localized)
open Change (Result diff)
open MatrixEnv (Bi)
open Paired (FormulaLink)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {d f g p q C s u x y i t N a b z : M}
variable {T : M → Prop} {mode : Bool}

def Value (d f p : M) :=
  Formed f ∧ Formed p ∧ ∀ D s u, Run d f p D s u →
    ∀ t r w, lt D t → lt (num 7) t → lt (high (S d)) t →
      Shift (S d) t s r → Shift (high (S d)) t u w → Bi D r w

variable [IsPA M]

private theorem formedConnect (mode : Bool) (wa : Formed a) (wb : Formed b) :
    Formed (connect mode a b) := by
  cases mode with
  | true => exact Syntax.imp wa wb
  | false => exact Syntax.conj wa wb

private theorem splitConnect (h : Shift i t (connect mode a b) s) :
    ∃ r w, s = connect mode r w ∧ Shift i t a r ∧ Shift i t b w := by
  cases mode with
  | true => exact Change.pullImp h
  | false => exact Change.pullConj h

private theorem inner (mode : Bool) (wg : Formed g)
    (row : FormulaLink (E T) (S d) g q) (hist : Run d g q C a b)
    (hz : lt (high (S d)) z) :
    Bi C (body mode d (andS (natZ d (S (S d))) (member d z)) a)
      (body mode (high d) (andS (guardAt d) (member (high d) z)) b) := by
  have zd : z ≠ d :=
    Ne.symm (diff (lt_trans (lt_of_lt_of_le (lt_succ_self d) (le_add_right _ (num 3))) hz))
  have zh : z ≠ high d := Ne.symm (diff (lt_trans (highLt (lt_succ_self d)) hz))
  have ⟨wa,wb⟩ := hist.forms wg row.1
  have ws := Syntax.conj (formedNat d (S (S d))) (Syntax.memF d z)
  have wt := Syntax.conj (Translate.guardAt_formed d) (Syntax.memF (high d) z)
  rw [body_eq,body_eq]
  refine bind mode (S (S (S (S (S d))))) (formedConnect _ ws wa) (formedConnect _ wt wb) ?_
  intro t r w fc small bound hs hu
  obtain ⟨i,m,rfl,hi,hm⟩ := splitConnect hs
  obtain ⟨k,n,rfl,hk,hn⟩ := splitConnect hu
  have lo := lt_trans (lt_succ_self d) (lt_succ_self _)
  have m₁ : Result d t (member d z) (member t z) :=
    Result.mem (.inl ⟨rfl,rfl⟩) (.inr ⟨zd,rfl⟩)
  have m₂ : Result (high d) t (member (high d) z) (member t z) :=
    Result.mem (.inl ⟨rfl,rfl⟩) (.inr ⟨zh,rfl⟩)
  have ei := ((Result.source lo).conj m₁) i hi
  have ek := ((Result.localAt (highPos d)).conj m₂) k hk
  subst i k
  have step := hist.extend fc small lo bound hm hn
  exact innerLogic mode (Change.compareGuard small bound) (Syntax.memF t z)
    (row.2 _ _ _ (env.mpr step))

private theorem shiftBody (mode : Bool) (ne : x ≠ y) (keep : Result y t N N)
    (silent : Stable y a) :
    Result y t (body mode x (andS N (member x y)) a)
      (body mode x (andS N (member x t)) a) := by
  have m : Result y t (member x y) (member x t) :=
    Result.mem (.inr ⟨ne,rfl⟩) (.inl ⟨rfl,rfl⟩)
  cases mode with
  | true => exact Result.all ne ((keep.conj m).imp (silent t))
  | false => exact Result.ex ne ((keep.conj m).conj (silent t))

theorem linked (mode : Bool) (val : Value d f p) (wg : Formed g)
    (sg : Stable (S d) g) (sq : Stable (high (S d)) q)
    (row : FormulaLink (E T) (S d) g q) :
    FormulaLink (E T) d (src mode d f g) (dst mode d p q) := by
  refine ⟨formedSide mode _ _ (Translate.guardAt_formed d) val.2.1 row.1,?_⟩
  intro C s u e
  obtain ⟨a,b,m,n,rfl,rfl,hf,hg,sb,sn⟩ := project (mode := mode) sg sq (env.mp e)
  obtain ⟨wa,wm⟩ := hf.forms val.1 val.2.1
  obtain ⟨wb,wn⟩ := hg.forms wg row.1
  have ws := Syntax.conj wa (formedBody mode d
    (Syntax.conj (formedNat d (S (S d))) (Syntax.memF d (S d))) wb)
  have wt := Syntax.conj wm (formedBody mode (high d)
    (Syntax.conj (Translate.guardAt_formed d) (Syntax.memF (high d) (high (S d)))) wn)
  refine bind (x := S d) (y := high (S d)) false (high (S d)) ws wt ?_
  intro z r w fc small bound hs hu
  obtain ⟨a',b',rfl,ha,hb⟩ := Change.pullConj hs
  obtain ⟨m',n',rfl,hm,hn⟩ := Change.pullConj hu
  have ns := diff (lt_succ_self d)
  have nt := diff (highLt (lt_succ_self d))
  have first : Result (S d) z (natZ d (S (S d))) (natZ d (S (S d))) :=
    Result.natural (.inr ⟨ns,rfl⟩) (lt_succ_self _)
  have second : Result (high (S d)) z (guardAt d) (guardAt d) :=
    Result.localize (.inr ⟨nt,rfl⟩) (highPos (S d))
  have eb := shiftBody mode ns first sb b' hb
  have en := shiftBody mode nt second sn n' hn
  subst b' n'
  exact combine (val.2.2 C a m hf z a' m' fc small bound ha hm) (inner mode wg row hg bound)

theorem allRule (val : Value d f p) (wg : Formed g)
    (sg : Stable (S d) g) (sq : Stable (high (S d)) q)
    (row : FormulaLink (E T) (S d) g q) :
    FormulaLink (E T) d (univ d f g) (univAt d p q) :=
  linked true val wg sg sq row

theorem exRule (val : Value d f p) (wg : Formed g)
    (sg : Stable (S d) g) (sq : Stable (high (S d)) q)
    (row : FormulaLink (E T) (S d) g q) :
    FormulaLink (E T) d (exist d f g) (existAt d p q) :=
  linked false val wg sg sq row

#check allRule
#print axioms allRule
#check exRule
#print axioms exRule
end LTF.B.FromTape.Witness.Walk.Bounded
