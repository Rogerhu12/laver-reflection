import LTF.TOP2.BranchOrigin
import LTF.TOP2.BranchPair
import LTF.TOP2.BranchInfinity
import LTF.TOP3.MatrixTerminal

/-!
# The literal lines on the original selected matrix

The original negative occurrence and the proof interval are retained.
The unresolved ZF origins are foundation and the two schemes.
The embedding origin and both arithmetic signs also remain in the
statement. No additional trial or extension of the host is used.
-/
namespace LTF.TOP3.Command.Age.Matrix
open Laver.Arith LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References LTF.B.HeadCheck LTF.B.Raw.ZACode
open Relative (Scale Look)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri finite slots)
open Syntax (limit peak)
variable {M : Type} [Ops M] [IsPA M] {s t h b v l H X B d q o : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S (limit d))} {U : M → M → Prop}

theorem fiveStages (d : M) : le (num 5) (stages d) := by
  let t := add (peak d) (peak d)
  have l : le (num 2 : M) (S (S t)) := by
    rw [numeral 1,numeral 0]
    exact Scale.incLe (Scale.incLe (zero_le _))
  have a : le (num 4 : M) (pow (num 2) (S (S t))) :=
    le_trans (.inr (num_pow 2 2)) (pow_le_pow_two l)
  have size := mul_le_mul_left a (num 3)
  rw [← num_mul] at size
  exact le_trans (le_of_lt (num_lt.mpr (by decide : 5 < 3 * 4))) (le_trans size (widthFits t))

variable (bk : Book J U)
  (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
    (limit d) (ceiling d) B v d)
  (hi : le (add (ceiling d) (S (S (peak d)))) H) (pos : lt (num 1) h)

include bk f hi pos in
theorem Book.reduceZF (hit : Wire.Occurs d q (one 7 o)) (ok : Checked (singleton q (one 7 o)) q)
    (source : ZFTest q o) (w z : state c.series (finite g p) d)
    (step : (walk c.series (finite g p) d).Step (stages d) w z)
    (no : Negative B v q w) :
    Runs (fixed .foundation) (pair o q) (num 1) ∨ ZF.Variable q o := by
  have low := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  rcases source with a|a|a|a|a
  · exact ((extOrigin bk f hi hit ok a).2 w z step no).elim
  · rw [(ZF.literal .empty a).2] at low no
    have root := bk.emptyRate (c := c) f hi (lt_trans zero_lt_one pos) low
    have room := le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 4))) (fourStages d)
    exact ((rateWeaken root room).2 w z step no).elim
  · rw [(ZF.literal .pair a).2] at low no
    have root := bk.pairRate (c := c) f hi low
    have room := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 4))) (fourStages d)
    exact ((rateWeaken root room).2 w z step no).elim
  · rw [(ZF.literal .infinity a).2] at low no
    have root := bk.infinityRate (c := c) f hi pos low
    exact ((rateWeaken root (fiveStages d)).2 w z step no).elim
  exact a

def OpenProgram (q o : M) :=
  (∃ u, o = one 7 u ∧ (Runs (fixed .foundation) (pair u q) (num 1) ∨ ZF.Variable q u)) ∨
    (∃ m, o = one 8 m ∧ Runs (LTF.B.Raw.instanceCode LTF.B.embedding) m q)

def Disputed (L : Series T h H l) (p : Env.Finite P b) (d B v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧ OpenProgram q o ∧
    ∃ w z : state L p d, (walk L p d).Step (stages d) w z ∧ Negative B v q w

include bk f hi pos in
theorem Book.reduceOrigin (r : StillOpen c.series (finite g p) d B v) :
    Disputed c.series (finite g p) d B v := by
  obtain ⟨q,o,hit,ok,a,w,z,step,no⟩ := r
  refine ⟨q,o,hit,ok,?_,w,z,step,no⟩
  rcases a with ⟨u,rfl,src⟩|emb
  · exact .inl ⟨u,rfl,bk.reduceZF (c := c) f hi pos hit ok src w z step no⟩
  exact .inr emb

def Residual (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (d q : M) :=
  ∃ I : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book I U ∧ Lines L (Env.edit p d) (atomAt L raw U d b)
      (limit d) (ceiling d) B v d ∧
      (Disputed L p d B v ∨ (LostOutput L p d B v q ∧ PositiveOutput L p d B v q))

theorem selectedResidual {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧ Rejected q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧
      le (add (ceiling (σ 5)) (S (S (peak (σ 5))))) (S (σ 4)) ∧
    ∃ b : M, ∃ P : Slots (actual η ok) (S (η 21)) M,
    ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank (η 26),
      Residual c.toChain.series (finite g p) (Heredity.Expiry.restrictedRows g p)
        (Heredity.Expiry.look g p) (σ 5) q := by
  obtain ⟨q,src,tape,rej,η,ok,old,cnt,c,pos,hi,b,P,r,z,p,g,I,U,B,v,bk,f,term⟩ :=
    selectedTerminal sel
  exact ⟨q,src,tape,rej,η,ok,old,cnt,c,pos,hi,b,P,r,z,p,g,I,U,B,v,bk,f,
    Or.imp (bk.reduceOrigin (c := c.toChain) f (le_trans hi (actualHeight ok cnt)) pos) id term⟩

#print axioms Book.reduceZF
#print axioms Book.reduceOrigin
#print axioms selectedResidual
end LTF.TOP3.Command.Age.Matrix
