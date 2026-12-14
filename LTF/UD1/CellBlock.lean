import LTF.UD1.CellSplit
import LTF.UD1.BlockView
import LTF.UD1.Scale

/-! Turn an observed multiplication and addition into precisely the
four local names of BlockView. The scale is supplied at slot 140 and
the external quotient, remainder and sum can be named independently. -/
namespace LTF.UD1.CellBlock
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge atScope canonical)
open GraphMove (replace)

def remote (i : Nat) := i < 136 ∨ (145 < i ∧ i ≠ 151)
def names (b q r z p : Nat) := remote b ∧ remote q ∧ remote r ∧
  remote z ∧ remote p ∧ r ≠ b

private def productAt := atScope .times 160 140 145 143
private def sumAt := atScope .plus 165 139 143 151

private def larger (r p z : Nat) :=
  all 140 (imp (eq r 140) (all 141 (imp (eq p 141)
    (all 142 (imp (eq z 142) (canonical .plus 165))))))

private def widen (r p z : Nat) : Rule (edge .plus r p z) (larger r p z) := by
  have d := Scale.liftAdd.specSelf.specSelf.specSelf
  rw [GraphForm.addEq (140 : Fin 160) 141 142 (by decide) (by decide),
    GraphForm.addEq (140 : Fin 165) 141 142 (by decide) (by decide)] at d
  exact underAll 140 (underImp (eq r 140) (underAll 141 (underImp (eq p 141)
    (underAll 142 (underImp (eq z 142) d)))))

variable {Γ : List Formula} {b q r z p : Nat}

private def product (x : Seq Γ (edge .times b q p)) (a : Seq Γ (eq b 140))
    (c : Seq Γ (eq q 145)) (d : Seq Γ (eq p 143)) (u : remote q) (v : remote p) :
    Seq Γ productAt := by
  unfold remote at u v
  have a' := x.spec.mp a
  have n : q ≠ 141 := by omega
  have m : p ≠ 141 := by omega
  have k : p ≠ 142 := by omega
  have t : Seq Γ (imp (eq q 145)
      (all 142 (imp (eq p 142) (atScope .times 160 140 145 142)))) := by
    have y := a'.inst 145 (by simp [allowed,
      show (canonical .times 160).allowed 141 145 = true by decide])
    simpa [change,canonical,n,m,
      GraphLink.move (m := 160) (i := 141) .times (by decide) (by decide),replace] using y
  have w : Seq Γ (imp (eq p 143) productAt) := by
    have y := (t.mp c).inst 143 (by simp [allowed,
      show (atScope .times 160 140 145 142).allowed 142 143 = true by decide])
    simpa [productAt,change,k,
      GraphLink.move (m := 160) (i := 142) .times (by decide) (by decide),replace] using y
  exact w.mp d

private def sum (x : Seq Γ (edge .plus r p z)) (a : Seq Γ (eq r 139))
    (c : Seq Γ (eq p 143)) (d : Seq Γ (eq z 151)) (u : remote r)
    (v : remote p) (s : remote z) : Seq Γ sumAt := by
  unfold remote at u v s
  have a' := (Seq.mp.liftTree (widen r p z)).mp x
  have t : Seq Γ (imp (eq r 139) (all 141 (imp (eq p 141)
      (all 142 (imp (eq z 142) (atScope .plus 165 139 141 142)))))) := by
    have n : r ≠ 140 := by omega
    have m : p ≠ 140 := by omega
    have k : z ≠ 140 := by omega
    have y := a'.inst 139 (by simp [allowed,
      show (canonical .plus 165).allowed 140 139 = true by decide])
    simpa [change,canonical,n,m,k,
      GraphLink.move (m := 165) (i := 140) .plus (by decide) (by decide),replace] using y
  have w : Seq Γ (imp (eq p 143)
      (all 142 (imp (eq z 142) (atScope .plus 165 139 143 142)))) := by
    have n : p ≠ 141 := by omega
    have m : z ≠ 141 := by omega
    have y := (t.mp a).inst 143 (by simp [allowed,
      show (atScope .plus 165 139 141 142).allowed 141 143 = true by decide])
    simpa [change,n,m,
      GraphLink.move (m := 165) (i := 141) .plus (by decide) (by decide),replace] using y
  have o : Seq Γ (imp (eq z 151) sumAt) := by
    have n : z ≠ 142 := by omega
    have y := (w.mp c).inst 151 (by simp [allowed,
      show (atScope .plus 165 139 143 142).allowed 142 151 = true by decide])
    simpa [sumAt,change,n,
      GraphLink.move (m := 165) (i := 142) .plus (by decide) (by decide),replace] using y
  exact o.mp d

private def decode : Rule (conj (mem 139 140) (conj productAt sumAt)) BlockOrder.leftBlock := by
  unfold BlockOrder.leftBlock MulCompare.shortGraph AddBlocks.add
  rw [GraphForm.mulEq (140 : Fin 160) 145 143 (by decide) (by decide),
    GraphForm.addEq (139 : Fin 165) 143 151 (by decide) (by decide)]
  exact (Seq.self (Γ := []) (conj (mem 139 140) (conj productAt sumAt))).proof

def datum (b q r z p : Nat) := conj (mem r b) (CellSplit.block b q r z p)
def input (b q r z p : Nat) (u v w : BlockView.Index) :=
  conj (datum b q r z p) (conj (eq b 140)
    (conj (eq q u.val) (conj (eq r v.val) (eq z w.val))))

variable (u v w : BlockView.Index)

private def context (b q r z p : Nat) (u v w : BlockView.Index) := [eq p 143,
  eq z 151,eq r 139,eq q 145,input b q r z p u v w]

private def wrapView (s : names b q r z p) :
    Seq (context b q r z p u v w) (BlockView.leftData u v w) := by
  let Δ := context b q r z p u v w
  have h : Seq Δ (input b q r z p u v w) := Seq.top.weak.weak.weak.weak
  have i : Seq Δ (eq p 143) := Seq.top
  have j : Seq Δ (eq z 151) := Seq.top.weak
  have k : Seq Δ (eq r 139) := Seq.top.weak.weak
  have l : Seq Δ (eq q 145) := Seq.top.weak.weak.weak
  obtain ⟨a,f,g,m,n,d⟩ := s
  have e := product h.first.second.first h.second.first l i f n
  have t := sum h.first.second.second k i j g n m
  have y := Edge.cross h.first.first k h.second.first d (by unfold remote at a; omega)
  have out := (Seq.mp.liftTree decode).mp (Seq.pair y (Seq.pair e t))
  have obs := h.second.second
  exact Seq.pair (Edge.chain (Edge.flip l) obs.first)
    (Seq.pair (Edge.chain (Edge.flip k) obs.second.first)
      (Seq.pair (Edge.chain (Edge.flip j) obs.second.second) out))

private theorem freshAt (s : names b q r z p) {i : Nat}
    (h : i = 145 ∨ i = 139 ∨ i = 151 ∨ i = 143) :
    (input b q r z p u v w).occurs i = false := by
  have x : (canonical .times 160).occurs i = false := by
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have y : (canonical .plus 160).occurs i = false := by
    rcases h with rfl | rfl | rfl | rfl <;> decide
  unfold names remote at s
  have a : i ≠ b := by omega
  have c : i ≠ q := by omega
  have d : i ≠ r := by omega
  have e : i ≠ z := by omega
  have f : i ≠ p := by omega
  have j : i ≠ 140 := by omega
  have k : i ≠ 141 := by omega
  have l : i ≠ 142 := by omega
  have g : 136 ≤ i := by omega
  simp [input,datum,CellSplit.block,edge,conj,occurs,x,y,a,c,d,e,f,j,k,l,
    Ne.symm (BlockView.below u g),Ne.symm (BlockView.below v g),Ne.symm (BlockView.below w g)]

def view (s : names b q r z p) :
    Rule (input b q r z p u v w) (BlockView.first u v w) := by
  let H := input b q r z p u v w
  have a : H.occurs 145 = false := freshAt u v w s (by decide)
  have c : H.occurs 139 = false := freshAt u v w s (by decide)
  have d : H.occurs 151 = false := freshAt u v w s (by decide)
  have e : H.occurs 143 = false := freshAt u v w s (by decide)
  have n := s
  unfold names remote at n
  have x : Seq [H] (BlockView.first u v w) := by
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt q 145)) _
      (by simp [Fresh,a]) (by simp [BlockView.first,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt r 139)) _
      (by simp [Fresh,c,occurs]; omega) (by simp [BlockView.first,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt z 151)) _
      (by simp [Fresh,d,occurs]; omega) (by simp [BlockView.first,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt p 143)) _
      (by simp [Fresh,e,occurs]; omega) (by simp [BlockView.first,ex,occurs])
    exact Seq.witness 145 (Seq.witness 139 (Seq.witness 151 (Seq.witness 143 (wrapView u v w s))))
  exact x.intro.proof

#print axioms view

end LTF.UD1.CellBlock
