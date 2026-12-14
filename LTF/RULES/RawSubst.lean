import LTF.RULES.RawValues

/-! Structural equations for the original Raw substitution program. -/
namespace LTF.RULES.RawTree
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun RawAccess
open LTF.LA2.Checker (Subst)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {x y d : M}

theorem atomNe (k : Nat) (i j : M) : atom k i j ≠ num 0 := nonzero _ _
theorem negNe (i : M) : Choice.negCode i ≠ num 0 := nonzero _ _

theorem indexChange {xp yp ip : B.Raw.A} {e i j : M}
    (hx : Runs xp e x) (hy : Runs yp e y) (hi : Runs ip e i)
    (h : Runs (.ite ip xp yp ip) e j) : Replacement.changeIndex x y i j := by
  rcases branch hi hx h with ⟨eq,out⟩ | ⟨ne,out⟩
  · exact .inl ⟨eq,RawRun.unique out hy⟩
  · exact .inr ⟨ne,RawRun.unique out hi⟩

theorem substEq {i j : M} (h : Subst x y (atom 0 i j) d) :
    ∃ u v, Replacement.changeIndex x y i u ∧ Replacement.changeIndex x y j v ∧
      d = atom 0 u v := by
  obtain ⟨a,b,u,v,_,_,_,_,run⟩ := (substGraph h).node (atomNe 0 i j)
  have rn := frameNode (pair x y) (atom 0 i j) u v
  have ri := RawFold.leftFrom rn (atomLeft 0 i j)
  have rj := RawFold.rightFrom rn (atomRight 0 i j)
  have rx := frameX x y (atom 0 i j) u v
  have ry := frameY x y (atom 0 i j) u v
  obtain ⟨s,t,hs,ht,e⟩ := twoRead 0 (mux0 (head rn) run)
  exact ⟨s,t,indexChange rx ry ri hs,indexChange rx ry rj ht,e⟩

theorem substMem {i j : M} (h : Subst x y (atom 1 i j) d) :
    ∃ u v, Replacement.changeIndex x y i u ∧ Replacement.changeIndex x y j v ∧
      d = atom 1 u v := by
  obtain ⟨a,b,u,v,_,_,_,_,run⟩ := (substGraph h).node (atomNe 1 i j)
  have rn := frameNode (pair x y) (atom 1 i j) u v
  have ri := RawFold.leftFrom rn (atomLeft 1 i j)
  have rj := RawFold.rightFrom rn (atomRight 1 i j)
  have rx := frameX x y (atom 1 i j) u v
  have ry := frameY x y (atom 1 i j) u v
  obtain ⟨s,t,hs,ht,e⟩ := twoRead 1 (mux1 (head rn) run)
  exact ⟨s,t,indexChange rx ry ri hs,indexChange rx ry rj ht,e⟩

theorem substNeg {i : M} (h : Subst x y (Choice.negCode i) d) :
    ∃ u, Subst x y i u ∧ d = Choice.negCode u := by
  obtain ⟨a,b,u,v,ha,_,ga,_,run⟩ := (substGraph h).node (negNe i)
  rw [RawRun.unique ha (negLeft i)] at ga
  have rn := frameNode (pair x y) (Choice.negCode i) u v
  have out := mux2 (head rn) run
  exact ⟨u,substRun ga,RawRun.unique out
    (one 2 (frameFirst (pair x y) (Choice.negCode i) u v))⟩

theorem substImp {i j : M} (h : Subst x y (atom 3 i j) d) :
    ∃ u v, Subst x y i u ∧ Subst x y j v ∧ d = atom 3 u v := by
  obtain ⟨a,b,u,v,ha,hb,ga,gb,run⟩ := (substGraph h).node (atomNe 3 i j)
  rw [RawRun.unique ha (atomLeft 3 i j)] at ga
  rw [RawRun.unique hb (atomRight 3 i j)] at gb
  have rn := frameNode (pair x y) (atom 3 i j) u v
  have out := mux3 (head rn) run
  exact ⟨u,v,substRun ga,substRun gb,RawRun.unique out
    (two 3 (frameFirst (pair x y) (atom 3 i j) u v)
      (frameSecond (pair x y) (atom 3 i j) u v))⟩

theorem substAll {i a : M} (h : Subst x y (atom 4 i a) d) :
    (i = x ∧ d = atom 4 i a) ∨
      (i ≠ x ∧ ∃ u, Subst x y a u ∧ d = atom 4 i u) := by
  obtain ⟨j,b,u,v,_,hb,_,gb,run⟩ := (substGraph h).node (atomNe 4 i a)
  rw [RawRun.unique hb (atomRight 4 i a)] at gb
  have rn := frameNode (pair x y) (atom 4 i a) u v
  have ri := RawFold.leftFrom rn (atomLeft 4 i a)
  have ra := RawFold.rightFrom rn (atomRight 4 i a)
  have rx := frameX x y (atom 4 i a) u v
  have rv := frameSecond (pair x y) (atom 4 i a) u v
  obtain ⟨j,b,hj,hb,e⟩ := twoRead 4 (mux4 (head rn) run)
  rw [RawRun.unique hj ri] at e
  rcases branch ri rx hb with ⟨eq,out⟩ | ⟨ne,out⟩
  · rw [RawRun.unique out ra] at e
    exact .inl ⟨eq,e⟩
  · rw [RawRun.unique out rv] at e
    exact .inr ⟨ne,v,substRun gb,e⟩

#print axioms substEq
#print axioms substNeg
#print axioms substImp
#print axioms substAll
end LTF.RULES.RawTree
