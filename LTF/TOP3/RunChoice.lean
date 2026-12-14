import LTF.TOP3.RunShape

/-! Branch instructions shared by the occurrence, capture, and
substitution folds. Only the constructor tag is a standard index. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
open Classical
variable {M : Type} [Ops M] [IsPA M] {x y i j a b c z : M}

namespace Method

def treeL (n : Raw.A) := n.tl.hd
def treeR (n : Raw.A) := n.tl.tl.hd
def ok : Raw.A := Raw.A.lit 1
def no : Raw.A := Raw.A.lit 0
def both (p q : Raw.A) := Raw.A.ite p ok q no
def either (p q : Raw.A) := Raw.A.ite p ok ok q
def same (p q : Raw.A) := Raw.A.ite p q ok no
def diff (p q : Raw.A) := Raw.A.ite p q no ok

def mux (k t0 t1 t2 t3 t4 : Raw.A) : Raw.A :=
  Raw.A.ite k (Raw.A.lit 0) t0
    (Raw.A.ite k (Raw.A.lit 1) t1
      (Raw.A.ite k (Raw.A.lit 2) t2 (Raw.A.ite k (Raw.A.lit 3) t3 t4)))

def args : Raw.A := Raw.A.pair Raw.A.id.hd Raw.A.id.tl.hd

noncomputable def select (i a b c d e : M) :=
  if i = num 0 then a else if i = num 1 then b else if i = num 2 then c else
  if i = num 3 then d else e

theorem atMux (k a b c d e : Raw.A) (x : M) :
    eval (mux k a b c d e) x =
      select (eval k x) (eval a x) (eval b x) (eval c x) (eval d x) (eval e x) := by
  simp only [mux,select,atIf,atLit]

theorem tag0 (a b c d e : M) : select (num 0) a b c d e = a := by simp [select]
theorem tag1 (a b c d e : M) : select (num 1) a b c d e = b := by simp [select,num_inj]
theorem tag2 (a b c d e : M) : select (num 2) a b c d e = c := by simp [select,num_inj]
theorem tag3 (a b c d e : M) : select (num 3) a b c d e = d := by simp [select,num_inj]
theorem tag4 (a b c d e : M) : select (num 4) a b c d e = e := by simp [select,num_inj]

theorem paramFold (f : Raw.A) (x y a : M) :
    eval (.foldP args Raw.A.id.tl.tl f) (pair x (pair y a)) = tree f (pair x y) a := by
  simp only [args,atFoldP,atPair,atId,atHd,atTl,hdPair,tlPair]

theorem firstArg (i : Nat) (a : M) (l : List M) : left (H.pack i (a :: l)) = a := by
  simp only [left,H.pack,List.foldr,hdPair,tlPair]

theorem secondArg (i : Nat) (a b : M) (l : List M) :
    right (H.pack i (a :: b :: l)) = b := by
  simp only [right,H.pack,List.foldr,hdPair,tlPair]

theorem tag (i : Nat) (l : List M) : hd (H.pack i l) = num i := hdPair ..

theorem packNe (i : Nat) (l : List M) : H.pack i l ≠ num 0 := nonzero _ _

end Method
#print axioms Method.atMux
end LTF.TOP3.Run
