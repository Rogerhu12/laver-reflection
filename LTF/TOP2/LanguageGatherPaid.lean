import LTF.TOP2.LanguageGatherCommand
import LTF.TOP2.BranchJointExtra
import LTF.TOP2.BranchCollect

/-!
# Payment of arbitrary fixed collection instances

The raw span program supplies the same two auxiliary slots
as the object formula. Only the binders of the free parameters
remain to be charged after the open command. The time bound
depends on the fixed formula alone.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


open LTF.B (Fm)
open LTF.B.ZFHelpers
open LTF.TOP2.Branch (Collects)

private theorem checks {f : B.Raw.A} {a b : Nat} (ok : f.run a = b) :
    B.HeadCheck.Runs f (num a : M) (num b) :=
  (B.HeadCheck.satGraph (M := M) Fin.elim0 f (.num a) (.num b)).mp
    (sound (f.ground ok) Fin.elim0)

theorem rawCode (f : Fm) : (num (Collects.body f).code : M) = code (num f.code) := by
  have width : Run.width (num f.code : M) = num (span f) :=
    Run.value (checks (B.Raw.span_code f))
  simp only [Collects.body,exF,andF,Fm.code,B.node,B.encList,id_eq,
    B.HeadCheck.numCons,num_add,code,clause,output,input,width]
  <;> rfl

private theorem quantCode (j : Nat) (f : Fm) :
    (num (Fm.all j f).code : M) = quant (num j) (num f.code) := by
  simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem bind (logic : Legal c g p v hi) (f : Fm)
    (base : lt (num f.code) d → LTF.TOP3.Command.Valid (Test.top _)
      (verdict c g p v hi) (num 13) (num f.code))
    (n : Nat) (lo : lt (num (bindBelow f n).code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num (13 + n)) (num (bindBelow f n).code) := by
  induction n with
  | zero =>
    intro w z path no
    exact base lo path no
  | succ n ih =>
    by_cases e : f.free n = true
    · simp only [bindBelow,if_pos e,quantCode] at lo ⊢
      intro w z path no
      exact logic.validAll (k := 13 + n) lo (ih (subLow lo)) path no
    simp only [bindBelow,if_neg e] at lo ⊢
    intro w z path no
    exact validLater (ih lo) (Nat.le_succ _) path no

theorem closedAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (f : Fm) (lo : lt (num (Collects.formula f).code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num (13 + span (Collects.body f))) (num (Collects.formula f).code) := by
  have base : lt (num (Collects.body f).code) d →
      LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 13)
        (num (Collects.body f).code) := by
    intro low
    rw [rawCode] at low ⊢
    have good : WF (num f.code : M) := checks (B.Raw.wf_code f)
    intro w z path no
    exact opened tbl logic good low path no
  intro w z path no
  exact bind logic (Collects.body f) base (span (Collects.body f)) lo path no

theorem paid (f : Fm) : Added.Paid [Collects.formula f] (13 + span (Collects.body f)) := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic _ budget a ha lo
  have eq : a = Collects.formula f := List.mem_singleton.mp ha
  subst a
  intro w o path bad
  exact Closes.weaken (closedAt tbl logic f lo) budget path bad

#print axioms rawCode
#print axioms closedAt
#print axioms paid
end LTF.TOP3.Command.Heredity.Expiry.Gather
