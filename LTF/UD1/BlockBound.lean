import LTF.UD1.AddRight
import LTF.C.Growth

/-! Complete the separation of two digit blocks. A strict comparison
with the second factor of the sum remains strict after the addition. -/
namespace LTF.UD1.BlockBound
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

def add (x y z : Fin 165) := OpenB.read (B.ArithGraph.addition x y z)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

def derive : Rule (conj (mem 151 142) (add 138 142 152)) (mem 151 152) := by
  let p := conj (mem 151 142) (add 138 142 152)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (imp (add 138 142 152) (AddRight.resultAt 138 142 152)) :=
    exactAt ((((Seq.mp.liftTree (Tree.generalize 162 (Tree.generalize 140 (Tree.generalize 150
      AddRight.derive)))).inst 138 (by decide +kernel)).inst 142 (by decide )).inst 152 (by decide +kernel)) (by decide +kernel)
  have r := a.mp h.second
  have f : Seq [p] (imp (Statement.inductiveAtZero.change 0 152) (transitive 152)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 152 (by decide +kernel)
  have s : Seq [p] (imp (mem 142 152) (all 2 (imp (mem 2 142) (mem 2 152)))) :=
    (f.mp r.first).inst 142 (by decide +kernel)
  have u : Seq [mem 142 152,p] (imp (mem 151 142) (mem 151 152)) :=
    (s.weak.mp Seq.top).inst 151 (by decide +kernel)
  have n : Seq [neg (mem 151 152),p] (neg (mem 142 152)) :=
    Seq.deny ((u.mp h.first.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have e := r.second.first.weak.mp n
  have d : Seq [neg (mem 151 152),p] (mem 151 152) := eqMove e h.first.weak rfl
  exact (Seq.raa d Seq.top).intro.proof

def distinct : Rule (mem 151 152) (neg (eq 151 152)) := by
  let Γ := [eq 151 152,mem 151 152]
  have h : Seq Γ (mem 151 152) := Seq.top.weak
  have e : Seq Γ (eq 151 152) := Seq.top
  have n : Seq Γ (neg (mem 152 152)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 152 (by decide +kernel)
  exact (Seq.deny (eqMove e h rfl) n).intro.proof

def absurd (p : Formula) : Rule (conj (mem 151 152) (eq 151 152)) p := by
  let q := conj (mem 151 152) (eq 151 152)
  have h : Seq [q] q := Seq.top
  have d : Seq [q] p := Seq.boom h.second ((Seq.mp.liftTree distinct).mp h.first)
  exact d.intro.proof

#print axioms derive
end LTF.UD1.BlockBound
