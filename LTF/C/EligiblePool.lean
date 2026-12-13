import LTF.C.GuardedGeometry
import LTF.B.Subst

/-! Separate the actual eligible graphs from 84. Use a parameter for
the validity formula so substitution never scans a Tarski predicate
during the separation argument. -/
namespace LTF.C.Hilbert.C2.Geometry.Pool
open Formula
open Descent (edge)
set_option maxRecDepth 8192

private theorem safeAway {p : Formula} {x : Nat} (h : p.occurs x = false) (y : Nat) :
    p.allowed x y = true := by
  have k : (toB p).free x = false := (occurs_toB x p).trans h
  exact (allowed_toB x y p).symm.trans (LTF.B.Fm.safe_not_free k y)

private theorem unchanged {p : Formula} {x : Nat} (h : p.occurs x = false) (y : Nat) :
    p.change x y = p := by
  have k : (toB p).free x = false := (occurs_toB x p).trans h
  have e := (change_toB x y p).symm.trans (LTF.B.Fm.sub_not_free k y)
  simpa only [OpenB.back] using congrArg fromB e

private def law (p : Formula) (i d s : Nat) :=
  all i (iff (mem i s) (conj (mem i d) p))

private def domainStep {p : Formula} {d s : Nat} (n : 0 ≠ d) (k : s ≠ d) (m : s ≠ 84)
    (f : p.occurs d = false) (a : Seq [] (all d (ex s (law p 0 d s)))) :
    Seq [] (ex s (law p 0 84 s)) := by
  have h := a.inst 84 (by simp [law,ex,iff,conj,allowed,m,safeAway f])
  simpa [law,ex,iff,conj,change,n,k,unchanged f] using h

private def setStep {p : Formula} {s : Nat} (n : 0 ≠ s) (m : s ≠ 84) (b : s ≠ 29)
    (f : p.occurs 29 = false) (g : p.occurs s = false)
    (a : Seq [] (ex s (law p 0 84 s))) : Tree (ex 29 (law p 0 84 29)) := by
  let t := all 29 (neg (law p 0 84 29))
  have h : Seq [t] t := Seq.top
  have r : Seq [t] (neg (law p 0 84 s)) := by
    have z := h.inst s (by simp [law,iff,conj,allowed,n,safeAway f])
    simpa [law,iff,conj,change,unchanged f] using z
  have v := Seq.gen s r (by simp [Fresh,t,law,iff,conj,occurs,Ne.symm n,m,b,g])
  exact (Seq.deny v a.weak).proof

private def separate (p : Formula) (big : 106 < p.bound) (f : p.occurs 29 = false) :
    Tree (ex 29 (law p 0 84 29)) := by
  let a := all p.domain (ex p.subset p.defining)
  have u : Seq [] (all p.domain (ex p.subset (law p 0 p.domain p.subset))) :=
    ⟨Tree.omitBind a a.bound (.leaf (.separation p))⟩
  have r := domainStep (p:=p) (d:=p.domain) (s:=p.subset)
    (by unfold domain; omega) (by unfold subset; omega)
    (by unfold subset domain; omega) (p.above (by unfold domain; omega)) u
  exact setStep (p:=p) (s:=p.subset) (by unfold subset domain; omega) (by unfold subset domain; omega)
    (by unfold subset domain; omega) f (p.above (by unfold subset domain; omega)) r

private def renameInput {p q : Formula} (f : p.occurs 110 = false)
    (a : p.allowed 0 110 = true) (e : p.change 0 110 = q) :
    Tree (imp (law p 0 84 29) (law q 110 84 29)) := by
  have h : Seq [law p 0 84 29] (law p 0 84 29) := Seq.top
  have r : Seq [law p 0 84 29] (iff (mem 110 29) (conj (mem 110 84) q)) := by
    have k := h.inst 110 (by simp [iff,conj,allowed,a])
    simpa [iff,conj,change,e] using k
  exact (Seq.gen 110 r (by simp [Fresh,law,iff,conj,occurs,f])).intro.proof

private def test (v : Formula) (f : Nat) := ex 106 (ex 107 (ex 108
  (conj v (conj (agrees f 108)
    (conj (edge f 27 106) (all 109 (imp (edge f 27 109) (eq 109 106))))))))

private def create (v : Formula) (z : v.occurs 0 = false) (s : v.occurs 29 = false)
    (i : v.occurs 110 = false) : Tree (ex 29 (law (test v 110) 110 84 29)) := by
  have big : 106 < (test v 0).bound := by
    unfold test ex
    rw [bound,bound]
    exact Nat.lt_of_lt_of_le (by decide : 106 < 106 + 1) (Nat.le_max_left _ _)
  have f : (test v 0).occurs 29 = false := by
    simp [test,ex,conj,occurs,s] <;> decide
  have g : (test v 0).occurs 110 = false := by
    simp [test,ex,conj,occurs,i] <;> decide
  have a : (test v 0).allowed 0 110 = true := by
    simp [test,ex,conj,allowed,safeAway z] <;> decide
  have e : (test v 0).change 0 110 = test v 110 := by
    simp [test,ex,conj,change,unchanged z] <;> decide
  exact Tree.mp (Stage.liftEx 29 (renameInput g a e)) (separate _ big f)

private theorem clearZero : (valid 108 106).occurs 0 = false := by decide +kernel
private theorem clearSet : (valid 108 106).occurs 29 = false := by decide +kernel
private theorem clearTest : (valid 108 106).occurs 110 = false := by decide +kernel

def lawTree : Tree (ex Height.pool poolLaw) :=
  create (valid 108 106) clearZero clearSet clearTest

private def keepFrame (p q : Formula) (f : p.occurs 29 = false) (r : Tree (ex 29 q)) :
    Tree (imp p (ex 29 (conj p q))) := by
  have a : Seq [p] (ex 29 q) := Seq.mp.liftTree r
  have h : Seq [p] (ex 29 (conj p q)) := Seq.obtainEx a
    (Seq.witness 29 (Seq.pair Seq.top.weak Seq.top))
    (by simp [Fresh,f]) (by simp [ex,occurs])
  exact h.intro.proof

private theorem frameFree : frame.occurs 29 = false := by decide +kernel

def derive : Tree (imp frame (ex Height.pool poolData)) :=
  keepFrame frame poolLaw frameFree lawTree

#check derive
#print axioms derive
end LTF.C.Hilbert.C2.Geometry.Pool
