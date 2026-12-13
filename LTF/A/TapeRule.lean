import LTF.A.TapeSpec

/-! The four substitution instructions on rows in an arbitrary PA model. -/
namespace LTF.A.Model.Sequence
variable {M : Type} [Ops M]

def tag (k : Nat) (xs : List M) := pair (num k) (xs.foldr pair (num 0))

def Drop (H : M → Prop) (r : M) :=
  ∃ a i s, r = tag 0 [a,i,s] ∧
    ((i = num 0 ∧ a = s) ∨
      ∃ x b j, a = pair x b ∧ i = S j ∧ H (tag 0 [b,j,s]))

def NumRow (H : M → Prop) (r : M) :=
  ∃ v t, r = tag 1 [v,t] ∧
    ((v = num 0 ∧ t = node 1 (num 0) (num 0)) ∨
      ∃ w u, v = S w ∧ t = node 2 u (num 0) ∧ H (tag 1 [w,u]))

def Same (t u x y z w : M) (k : Nat) := t = node k x y ∧ u = node k z w

def TermRow (H : M → Prop) (r : M) :=
  ∃ a h t u, r = tag 2 [a,h,t,u] ∧
    ((∃ i, t = node 0 i (num 0) ∧ ((lt i h ∧ u = t) ∨
        ∃ j v, i = add h j ∧ (∃ s, H (tag 0 [a,j,pair v s])) ∧ H (tag 1 [v,u]))) ∨
     (t = node 1 (num 0) (num 0) ∧ u = t) ∨
     (∃ x y, t = node 2 x (num 0) ∧ u = node 2 y (num 0) ∧ H (tag 2 [a,h,x,y])) ∨
     (∃ x y z w, H (tag 2 [a,h,x,z]) ∧ H (tag 2 [a,h,y,w]) ∧
       (Same t u x y z w 3 ∨ Same t u x y z w 4 ∨ Same t u x y z w 5)))

def MatrixRow (H : M → Prop) (r : M) :=
  ∃ a h p q, r = tag 3 [a,h,p,q] ∧
    ((p = node 10 (num 0) (num 0) ∧ q = p) ∨
      ∃ x y z w,
        ((Same p q x y z w 6 ∨ Same p q x y z w 7) ∧
          H (tag 2 [a,h,x,z]) ∧ H (tag 2 [a,h,y,w])) ∨
        ((Same p q x y z w 8 ∨ Same p q x y z w 9) ∧
          H (tag 3 [a,h,x,z]) ∧ H (tag 3 [a,h,y,w])) ∨
        ((Same p q x y z w 11 ∨ Same p q x y z w 12) ∧
          H (tag 2 [a,h,x,z]) ∧ H (tag 3 [a,S h,y,w])))

def Rule (H : M → Prop) (r : M) :=
  Drop H r ∨ NumRow H r ∨ TermRow H r ∨ MatrixRow H r

end LTF.A.Model.Sequence
