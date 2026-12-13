import LTF.UD1.BlockOrder

/-! Expose a decomposition in either argument position of the order
lemma. Only the local quotient, remainder, sum and product witnesses
are renamed. The external numbers and the common radix are unchanged. -/
namespace LTF.UD1.BlockView
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open AddBlocks (add)

abbrev Index := Fin 136

def payload (q r z p : Fin 160) := conj (mem r.val 140)
  (conj (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) q p))
    (add r.castSucc.castSucc.castSucc.castSucc.castSucc
      p.castSucc.castSucc.castSucc.castSucc.castSucc
      z.castSucc.castSucc.castSucc.castSucc.castSucc))

def observation (q r z p : Fin 160) (x y v : Index) := conj (eq q.val x.val)
  (conj (eq r.val y.val) (conj (eq z.val v.val) (payload q r z p)))

abbrev leftData (x y v : Index) := observation 145 139 151 143 x y v
abbrev rightData (x y v : Index) := observation 141 138 152 142 x y v
def first (x y v : Index) := ex 145 (ex 139 (ex 151 (ex 143 (leftData x y v))))
def second (x y v : Index) := ex 141 (ex 138 (ex 152 (ex 142 (rightData x y v))))

private def renameOne {Γ : List Formula} {i : Nat} (j : Nat) {p q : Formula}
    (d : Seq Γ p) (e : q.change i j = p) (h : q.allowed i j = true) : Seq Γ (ex i q) := by
  have n : Seq (all i (neg q)::Γ) (all i (neg q)) := Seq.top
  have u : Seq Γ (q.change i j) := e.symm ▸ d
  exact Seq.deny u.weak (n.inst j h)

theorem below (x : Index) {i : Nat} (h : 136 ≤ i) : x.val ≠ i := by omega

private theorem obs0 (x y v : Index) :
    observation 145 139 151 143 x y v = conj (eq 145 x.val)
      (conj (eq 139 y.val) (conj (eq 151 v.val) (payload 145 139 151 143))) := rfl

private theorem obs1 (x y v : Index) :
    observation 145 139 151 142 x y v = conj (eq 145 x.val)
      (conj (eq 139 y.val) (conj (eq 151 v.val) (payload 145 139 151 142))) := rfl

private theorem obs2 (x y v : Index) :
    observation 145 139 152 142 x y v = conj (eq 145 x.val)
      (conj (eq 139 y.val) (conj (eq 152 v.val) (payload 145 139 152 142))) := rfl

private theorem obs3 (x y v : Index) :
    observation 145 138 152 142 x y v = conj (eq 145 x.val)
      (conj (eq 138 y.val) (conj (eq 152 v.val) (payload 145 138 152 142))) := rfl

private theorem obs4 (x y v : Index) :
    observation 141 138 152 142 x y v = conj (eq 141 x.val)
      (conj (eq 138 y.val) (conj (eq 152 v.val) (payload 141 138 152 142))) := rfl

private theorem changeProduct : (payload 145 139 151 142).change 142 143 =
    payload 145 139 151 143 := by decide +kernel

private def copyProduct {Γ : List Formula} {x y v : Index} (d : Seq Γ (leftData x y v)) :
    Seq Γ (ex 142 (observation 145 139 151 142 x y v)) := by
  apply renameOne 143 d
  · have a : x.val ≠ 142 := below x (by decide)
    have b : y.val ≠ 142 := below y (by decide)
    have c : v.val ≠ 142 := below v (by decide)
    simp [leftData,obs0,obs1,obs2,obs3,obs4,conj,change,a,b,c,changeProduct]
  · simp [obs0,obs1,obs2,obs3,obs4,conj,allowed,
      show (payload 145 139 151 142).allowed 142 143 = true by decide]

private theorem changeSum : (payload 145 139 152 142).change 152 151 =
    payload 145 139 151 142 := by decide +kernel

private def copySum {Γ : List Formula} {x y v : Index} (d : Seq Γ (ex 142 (observation 145 139 151 142 x y v))) :
    Seq Γ (ex 152 (ex 142 (observation 145 139 152 142 x y v))) := by
  apply renameOne 151 d
  · have a : x.val ≠ 152 := below x (by decide)
    have b : y.val ≠ 152 := below y (by decide)
    have c : v.val ≠ 152 := below v (by decide)
    simp [obs0,obs1,obs2,obs3,obs4,ex,conj,change,a,b,c,changeSum]
  · simp [obs0,obs1,obs2,obs3,obs4,ex,conj,allowed,
      show (payload 145 139 152 142).allowed 152 151 = true by decide]

private theorem changeRemainder : (payload 145 138 152 142).change 138 139 =
    payload 145 139 152 142 := by decide +kernel

private def copyRemainder {Γ : List Formula} {x y v : Index} (d : Seq Γ (ex 152 (ex 142 (observation 145 139 152 142 x y v)))) :
    Seq Γ (ex 138 (ex 152 (ex 142 (observation 145 138 152 142 x y v)))) := by
  apply renameOne 139 d
  · have a : x.val ≠ 138 := below x (by decide)
    have b : y.val ≠ 138 := below y (by decide)
    have c : v.val ≠ 138 := below v (by decide)
    simp [obs0,obs1,obs2,obs3,obs4,ex,conj,change,a,b,c,changeRemainder]
  · simp [obs0,obs1,obs2,obs3,obs4,ex,conj,allowed,
      show (payload 145 138 152 142).allowed 138 139 = true by decide]

private theorem changeQuotient : (payload 141 138 152 142).change 141 145 =
    payload 145 138 152 142 := by decide +kernel

private def copyQuotient {Γ : List Formula} {x y v : Index} (d : Seq Γ (ex 138 (ex 152 (ex 142 (observation 145 138 152 142 x y v))))) :
    Seq Γ (ex 141 (ex 138 (ex 152 (ex 142 (observation 141 138 152 142 x y v))))) := by
  apply renameOne 145 d
  · have a : x.val ≠ 141 := below x (by decide)
    have b : y.val ≠ 141 := below y (by decide)
    have c : v.val ≠ 141 := below v (by decide)
    simp [obs0,obs1,obs2,obs3,obs4,ex,conj,change,a,b,c,changeQuotient]
  · simp [obs0,obs1,obs2,obs3,obs4,ex,conj,allowed,
      show (payload 141 138 152 142).allowed 141 145 = true by decide]

private def turn {x y v : Index} : Rule (leftData x y v) (second x y v) := by
  have h : Seq [leftData x y v] (leftData x y v) := Seq.top
  exact (copyQuotient (copyRemainder (copySum (copyProduct h)))).intro.proof

theorem hidden (x y v : Index) {i : Nat} (hi : 136 ≤ i)
    (a : i ≠ 141) (b : i ≠ 138) (c : i ≠ 152)
    (p : (payload 141 138 152 142).occurs i = false) :
    (second x y v).occurs i = false := by
  simp [second,ex,rightData,obs0,obs1,obs2,obs3,obs4,conj,occurs,a,b,c,p,
    Ne.symm (below x hi),Ne.symm (below y hi),Ne.symm (below v hi)]

def mirror (x y v : Index) : Rule (first x y v) (second x y v) :=
  forgetOne 145 (hidden x y v (by decide) (by decide) (by decide) (by decide) (by decide))
    (forgetOne 139 (hidden x y v (by decide) (by decide) (by decide) (by decide) (by decide))
      (forgetOne 151 (hidden x y v (by decide) (by decide) (by decide) (by decide) (by decide))
        (forgetOne 143 (hidden x y v (by decide) (by decide) (by decide) (by decide) (by decide))
          turn)))

def numbers (x y : Index) := conj (inductiveAtZero.change 0 x.val)
  (inductiveAtZero.change 0 y.val)

#print axioms mirror

end LTF.UD1.BlockView
