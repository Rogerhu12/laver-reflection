import LTF.GROWTH.Witness.Retain
import LTF.GROWTH.Double

/-! Read all the arguments of the matrix from one finite sample.
The two obstructions use the same named input and moving bound.
For the second obstruction only the record needs the bound. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}
open LTF.RULES.LongTrial.Number (Tuple)

def one (p : M) : Obstruction M where
  fails x t := ∀ y, lt y t → ¬ Valued p x y
  defined := by
    unfold Definable₂ Valued
    apply dp_all
    exact dp_imp (dp_lt (dt_var 0) (dt_var 2))
      (dp_not (app₂ SUPPLY.Output.holdsDef (dt_const p)
        (dt_pair (dt_var 0) (dt_pair (dt_var 1) (dt_const (num 0))))))
  lower h no y e := no y (lt_trans e h)

def both (p : M) : Obstruction M where
  fails x t := ∀ c z, lt c t → ¬ Valued₃ p x c z
  defined := by
    unfold Definable₂ Valued₃
    apply dp_all
    apply dp_all
    exact dp_imp (dp_lt (dt_var 1) (dt_var 3))
      (dp_not (app₂ SUPPLY.Output.holdsDef (dt_const p)
        (dt_pair (dt_var 0) (dt_pair (dt_var 1)
          (dt_pair (dt_var 2) (dt_const (num 0)))))))
  lower h no c z e := no c z (lt_trans e h)

theorem emptyTuple : Tuple (J u) (num 0) (num 0) :=
  ⟨num 0,drops_start _,drops_start _,fun _ h => (not_lt_zero _ h).elim⟩

def inputRow (M : Type) [Ops M] := pair (source (M := M)) (num 0)

theorem Book.deny {p : M} (B : Book D G (one p)) (L : Kit D.raw)
    (h : L.Digit B.arith y) : ¬ G p (pair y (inputRow M)) := by
  obtain ⟨k,u,ls,li,le,lp,s,x,t,_,no,atx,⟨cap,_⟩,_⟩ :=
    B.four source limit (pair y (inputRow M)) p
  have ly := lt_trans (fst_lt_pair ..) le
  obtain ⟨v,val,small⟩ := (cap y ly li).mp (B.bounded L h)
  have row := extendTuple (extendTuple emptyTuple (atx ls)) val
  exact fun e => no v small ((s.truth p _ lp le _ row).mp e)

theorem Book.denyBoth {p : M} (B : Book D G (both p)) (L : Kit D.raw)
    (hc : L.Digit B.arith y) (hz : L.Digit B.arith z) :
    ¬ G p (pair z (pair y (inputRow M))) := by
  obtain ⟨k,u,ls,li,le,lp,s,x,t,_,no,atx,⟨cap,_⟩,_⟩ :=
    B.four source limit (pair z (pair y (inputRow M))) p
  have lz := lt_trans (fst_lt_pair ..) le
  have ly := lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) le)
  obtain ⟨v,val,small⟩ := (cap y ly li).mp (B.bounded L hc)
  obtain ⟨w,out,_⟩ := (cap z lz li).mp (B.bounded L hz)
  have row := extendTuple (extendTuple (extendTuple emptyTuple (atx ls)) val) out
  exact fun e => no v w small ((s.truth p _ lp le _ row).mp e)

#print axioms Book.deny
#print axioms Book.denyBoth
end LTF.GROWTH.Witness
