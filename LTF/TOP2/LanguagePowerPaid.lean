import LTF.TOP2.LanguagePowerCommand
import LTF.TOP2.BranchPower
import LTF.TOP2.BranchJointExtra

/-!
# Charging both polarities on the original trial

The code calculation is uniform in the binary matrix. The actual
matrix reads membership in the matching quotient. The charge of
twenty steps is independent of the size of that formula.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


open LTF.B (Fm)
open LTF.TOP2.Branch

private def Quotes (f : Fm) (q : M) : Prop := num f.code = q

private theorem memQuote (i j : Nat) :
    Quotes (.mem i j) (holds (num i : M) (num j)) := by
  simp only [Quotes,Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem eqQuote (i j : Nat) :
    Quotes (.eq i j) (equal (num i : M) (num j)) := by
  simp only [Quotes,Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

section
variable {f f' : Fm} {q q' : M}

private theorem notQuote (h : Quotes f q) : Quotes (.neg f) (opposite q) := by
  unfold Quotes at h ⊢
  rw [← h]
  simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem impQuote (h : Quotes f q) (k : Quotes f' q') :
    Quotes (.imp f f') (arrow q q') := by
  unfold Quotes at h k ⊢
  rw [← h,← k]
  simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem allQuote (i : Nat) (h : Quotes f q) :
    Quotes (.all i f) (quant (num i) q) := by
  unfold Quotes at h ⊢
  rw [← h]
  simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem bothQuote (h : Quotes f q) (k : Quotes f' q') :
    Quotes (B.ZFHelpers.andF f f') (conj q q') :=
  notQuote (impQuote h (notQuote k))

private theorem someQuote (i : Nat) (h : Quotes f q) :
    Quotes (B.ZFHelpers.exF i f) (existsC (num i) q) :=
  notQuote (allQuote i (notQuote h))

private theorem carryQuote (h : Quotes f q) :
    Quotes (Merge.carry f) (bridge q) :=
  impQuote h (allQuote 1 (impQuote (eqQuote 1 2) h))

private theorem probesQuote (h : Quotes f q) :
    Quotes (Merge.probes f) (probes q) :=
  allQuote 0 (allQuote 1 (impQuote (memQuote 0 4) (impQuote (eqQuote 1 3)
    (bothQuote (carryQuote h) (carryQuote (notQuote h))))))

private theorem commandQuote (h : Quotes f q) :
    Quotes (Merge.powerFor f) (command q) :=
  allQuote 4 (someQuote 5 (allQuote 2 (someQuote 3
    (bothQuote (memQuote 3 5) (probesQuote h)))))

end

theorem rawCode (f : Fm) :
    (num (Merge.powerFor f).code : M) = command (num f.code) :=
  commandQuote (f := f) (q := (num f.code : M)) rfl

private theorem atCode (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (f : Fm) (free : ∀ i, 2 ≤ i → f.free i = false)
    (eq : r = command (num f.code)) (lo : lt r d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 20) r := by
  rw [eq] at lo ⊢
  intro w z path no
  exact opened tbl logic f rfl free lo path no

theorem general (f : Fm) (free : ∀ i, 2 ≤ i → f.free i = false) :
    Added.Paid [Merge.powerFor f] 20 := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic _ budget a ha lo
  have eq : a = Merge.powerFor f := List.mem_singleton.mp ha
  subst a
  intro w o path bad
  exact Closes.weaken
    (atCode (r := num (Merge.powerFor f).code) tbl logic f free (rawCode f) lo) budget path bad

theorem paid : Added.Paid [Merge.powerTest] 20 :=
  general Merge.powerMatrix Merge.freePower

#print axioms rawCode
#print axioms general
#print axioms paid
end LTF.TOP3.Command.Heredity.Expiry.Power
