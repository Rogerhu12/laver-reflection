import LTF.UD1.GuardBounds

/-! D15, the reverse lookup. To keep the translated digit intact, move
the two numeral guards to slots 120 and 122. The proposed zero entry
is then a direct instance of decode with the original code in slot 2. -/
namespace LTF.UD1.GuardBounds
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def oneAtRow := OpenB.read (B.ArithGraph.numeral 1 (120 : Fin 160))
def zeroAtOutput := vacuous 122

def guarded (p : Formula) := all 120 (imp oneAtRow (all 122 (imp zeroAtOutput
  (all 121 (imp (mem 121 72) (imp (pos 121) p))))))

private def valid := conj (all 124 (imp one (mem 124 70)))
  (conj (all 125 (imp zero (mem 125 70))) (all 121 (imp (mem 121 72) (mem 121 70))))

private def underGuard := conj valid (conj safeRow decode)
private def ctx := [pos 121,mem 121 72,zeroAtOutput,oneAtRow,underGuard]

private def test : Rule underGuard (guarded (neg digit)) := by
  have h : Seq ctx underGuard := Seq.top.weak.weak.weak.weak
  have a : Seq ctx oneAtRow := Seq.top.weak.weak.weak
  have b : Seq ctx zeroAtOutput := Seq.top.weak.weak
  have m : Seq ctx (mem 121 72) := Seq.top.weak
  have p : Seq ctx (pos 121) := Seq.top
  have x : Seq ctx (imp oneAtRow (mem 120 70)) := h.first.first.inst 120 (by decide)
  have y : Seq ctx (imp zeroAtOutput (mem 122 70)) := h.first.second.first.inst 122 (by decide)
  have i : Seq ctx inside := Seq.pair
    (Seq.pair (x.mp a) (h.first.second.second.spec.mp m))
    (y.mp b)
  have d := h.second.second.spec.spec.spec.mp i
  have t : Seq ctx (imp oneAtRow (all 125 (imp zero (all 121
      (imp (mem 121 72) (imp (pos 121) (neg (represents 120 121 125)))))))) :=
    h.second.first.inst 120 (by decide)
  have z : Seq ctx (imp zeroAtOutput (all 121
      (imp (mem 121 72) (imp (pos 121) (neg (represents 120 121 122)))))) :=
    (t.mp a).inst 122 (by decide)
  have v := Seq.deny (d.weak.mp Seq.top) (((z.mp b).spec.mp m).mp p).weak
  have r := Seq.gen 121 v.intro.intro (fresh (by decide))
  have s := Seq.gen 122 r.intro (fresh (by decide))
  exact (Seq.gen 120 s.intro (fresh (by decide))).intro.proof

private def positions : Rule sized valid := by
  have h : Seq [sized] sized := Seq.top
  have u := Seq.gen 124 ((Seq.mp.liftTree firstRow).mp h) (fresh (by decide))
  have v := Seq.gen 125 ((Seq.mp.liftTree outputZero).mp h) (fresh (by decide))
  exact (Seq.pair u (Seq.pair v ((Seq.mp.liftTree column).mp h))).intro.proof

def reverseLookup : Rule exactCode (guarded (neg digit)) := by
  have h : Seq [exactCode] exactCode := Seq.top
  have a : Seq [exactCode] indexed := h.first.first.first
  have i := (Seq.mp.liftTree positions).mp a.first
  have n := a.second.second.second.second
  exact ((Seq.mp.liftTree test).mp (Seq.pair i (Seq.pair n h.second))).intro.proof

#print axioms reverseLookup
end LTF.UD1.GuardBounds
