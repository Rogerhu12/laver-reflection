import LTF.TOP2.LanguagePathFound
import LTF.TOP2.BranchJointExtra

/-!
# A paid command for the first two powers

At most two objects have no two-edge path. Both witnesses are
chosen before the challenger is known. The entire trial domain is
used for the outer universal and the two membership witnesses.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Short
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def query (a r i j k : M) :=
  quant i (arrow (opposite (equal i a))
    (arrow (opposite (equal i r)) (pathC i j k)))

def code (a r i j k : M) := existsC a (existsC r (query a r i j k))

private theorem test (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (S (S (num 0))) h)
    (lo : lt (query a r i j k) d) (ai : a ≠ i) (ri : r ≠ i)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (zero : atOld w a (beta (num 0))) (one : atOld w r (beta (S (num 0))))
    (step : Point.Step (num 11) w o) :
    (verdict c g p v hi (query a r i j k)).pos o := by
  have p₀ := lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) pos)
  let D := (atFixed c g p d a (beta (num 0)) (fun _ l f => Names.betaPush p₀ l f _)).both
    (atFixed c g p d r (beta (S (num 0))) (fun _ l f => Names.betaPush p₀ l f _))
  have sub := subLow lo
  have h := argR sub
  apply logic.allYes (D := D) (k := 10) lo step ⟨zero,one⟩
  rintro u u' z time ⟨first,second⟩ edit
  have m : D u' := ⟨(show atOld u a _ from first).edit edit ai,
    (show atOld u r _ from second).edit edit ri⟩
  rw [numeral 9] at time
  apply (logic.imp sub).abstracted (P := D) _ time m
  rintro q q' path ⟨old,neq,no⟩
  have left := argL sub
  have right := argL h
  rw [logic.flip left] at neq
  let N := (verdict c g p v hi (equal i a)).neg
  rw [numeral 8] at path
  have yes : (verdict c g p v hi (arrow (opposite (equal i r)) (pathC i j k))).pos q' := by
    apply (logic.imp h).abstracted (P := D.both N) _ path ⟨old,neq⟩
    rintro z z' travel ⟨⟨⟨m,n⟩,no₀⟩,no₁,bad⟩
    rw [logic.flip right] at no₁
    exact collision tbl logic pos (argR h) ij ik jk (insideNeg left)
      (insideNeg right) (varLow lo) m n travel no₀ no₁ bad
  exact (verdict c g p v hi _).reject.clash yes ((verdict c g p v hi _).neg.stable path no)

theorem openAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (S (S (num 0))) h)
    (lo : lt (code a r i j k) d) (ar : a ≠ r) (ai : a ≠ i) (ri : r ≠ i)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 15) (code a r i j k) := by
  apply validAt
  intro w o step
  have p₁ := lt_trans (lt_succ_self _) pos
  have p₀ := lt_trans (lt_succ_self _) p₁
  have h := (exLow lo).2
  obtain ⟨u,change,zero⟩ := installOld (x := beta (num 0)) w (exLow lo).1
    ⟨w.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le p₀ w.front.start)⟩
  obtain ⟨v',edit,one⟩ := installOld (x := beta (S (num 0))) u (exLow h).1
    ⟨u.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le p₁ u.front.start)⟩
  apply logic.exLater (k := 13) lo step change
  intro y path
  apply logic.exLater (k := 11) h path edit
  intro z travel
  exact test tbl logic pos (exLow h).2 ai ri ij ik jk (zero.edit edit ar) one travel

open B.ZFHelpers (exF andF)

def formulaAt (a r i j k : Nat) : B.Fm :=
  exF a (exF r (.all i (.imp (.neg (.eq i a)) (.imp (.neg (.eq i r))
    (exF j (exF k (andF (.mem j i) (.mem k j))))))))

def formula : B.Fm := formulaAt 0 1 2 3 4

theorem closed (i : Nat) : formula.free i = false := by
  simp [formula,formulaAt,exF,andF,B.Fm.free]
  <;> grind

private theorem rawCode (a r i j k : Nat) :
    (num (formulaAt a r i j k).code : M) = code (num a) (num r) (num i) (num j) (num k) := by
  simp only [formulaAt,exF,andF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem atCode {q : M} (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 2) h) (eq : q = code (num 0) (num 1) (num 2) (num 3) (num 4))
    (lo : lt q d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 15) q := by
  rw [eq] at lo ⊢
  rw [numeral 1,numeral 0] at pos
  have ne {a b : Nat} (q : a ≠ b) : (num a : M) ≠ num b := fun e => q (num_inj.mp e)
  intro w z path no
  exact openAt tbl logic pos lo (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) path no

theorem pathPaid (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 2) h) (lo : lt (num formula.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 15) (num formula.code) :=
  atCode tbl logic pos (q := num formula.code) (rawCode 0 1 2 3 4) lo

theorem paid : Added.Paid [formula] 15 := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic height budget q hq lo
  have eq : q = formula := List.mem_singleton.mp hq
  subst q
  have pos := lt_trans (num_lt.mpr (by decide : 2 < 15)) (lt_of_le_of_lt budget height)
  intro w z path no
  exact Closes.weaken (pathPaid tbl logic pos lo) budget path no

#print axioms pathPaid
#print axioms paid
end LTF.TOP3.Command.Heredity.Expiry.Short
