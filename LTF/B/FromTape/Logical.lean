import LTF.B.FromTape.ScanTotal
import LTF.B.FromTape.SourceRows

/-! Direct construction of the seven logical annotations.
Inputs to the substitution cases include the exact safety and output
graphs on the triple (x,y,formula). -/
namespace LTF.B.FromTape.Logical
open LTF.A.Model HeadCheck Scan
open Source (equal negS impS allS)
open Raw.LogicCheck (meet test)
variable {M : Type} [Ops M] {x y z t i : M} {a b c : Raw.A}

theorem left (h : Runs a x (num 1)) : Runs (Raw.LogicCheck.join a b) x (num 1) :=
  ifPos h (litRun 1 x) (litRun 1 x)

theorem both (h : Runs a x (num 1)) (g : Runs b x (num 1)) :
    Runs (meet a b) x (num 1) := ifPos h (litRun 1 x) g

theorem same (h : Runs a x y) (g : Runs b x y) :
    Runs (test a b) x (num 1) := ifPos h g (litRun 1 x)

theorem one (k : Nat) (h : Runs a x y) : Runs (.tag k [a]) x (H.pack k [y]) :=
  pairRun (litRun k x) (pairRun h (litRun 0 x))

theorem two (k : Nat) (h : Runs a x y) (g : Runs b x z) :
    Runs (.tag k [a,b]) x (H.pack k [y,z]) :=
  pairRun (litRun k x) (pairRun h (pairRun g (litRun 0 x)))

theorem three (k : Nat) (h : Runs a x y) (g : Runs b x z) (f : Runs c x t) :
    Runs (.tag k [a,b,c]) x (H.pack k [y,z,t]) :=
  pairRun (litRun k x) (pairRun h (pairRun g (pairRun f (litRun 0 x))))

variable [IsPA M]

theorem right (h : Runs b x (num 1)) : Runs (Raw.LogicCheck.join a b) x (num 1) := by
  obtain ⟨v,hv⟩ := total a x
  by_cases e : v = num 1
  · subst v
    exact left hv
  exact ifNeg hv (litRun 1 _) e h

variable {p q r u : M}

theorem kRule (hp : WF p) (hq : WF q) :
    Ax (H.pack 0 [p,q]) (impS p (impS q p)) := by
  have d := idRun (pair (H.pack 0 [p,q]) (impS p (impS q p)))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply left
  exact both (same (hdRun d) (two 0 a b)) (both
    (both (compRun a hp) (compRun b hq)) (same (tlRun d) (two 3 a (two 3 b a))))

theorem sRule (hp : WF p) (hq : WF q) (hr : WF r) :
    Ax (H.pack 1 [p,q,r])
      (impS (impS p (impS q r)) (impS (impS p q) (impS p r))) := by
  have d := idRun (pair (H.pack 1 [p,q,r])
    (impS (impS p (impS q r)) (impS (impS p q) (impS p r))))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  have c := hdRun (tlRun (tlRun l))
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply left
  exact both (same (hdRun d) (three 1 a b c))
    (both (both (compRun a hp) (compRun b hq)) (both (compRun c hr)
      (same (tlRun d) (two 3 (two 3 a (two 3 b c)) (two 3 (two 3 a b) (two 3 a c))))))

theorem contraRule (hp : WF p) (hq : WF q) :
    Ax (H.pack 2 [p,q]) (impS (impS (negS q) (negS p)) (impS p q)) := by
  have d := idRun (pair (H.pack 2 [p,q]) (impS (impS (negS q) (negS p)) (impS p q)))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply right
  apply left
  exact both (same (hdRun d) (two 2 a b)) (both
    (both (compRun a hp) (compRun b hq))
    (same (tlRun d) (two 3 (two 3 (one 2 b) (one 2 a)) (two 3 a b))))

theorem specRule (hp : WF p) (safe : Runs Raw.safe (pair x (pair y p)) (num 1))
    (sub : Runs Raw.subst (pair x (pair y p)) u) :
    Ax (H.pack 3 [x,y,p]) (impS (allS x p) u) := by
  have d := idRun (pair (H.pack 3 [x,y,p]) (impS (allS x p) u))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  have c := hdRun (tlRun (tlRun l))
  have xy := pairRun a (pairRun b c)
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply right
  apply right
  apply left
  exact both (same (hdRun d) (three 3 a b c)) (both (compRun c hp)
    (both (compRun xy safe) (same (tlRun d) (two 3 (two 4 a c) (compRun xy sub)))))

theorem distRule (hp : WF p) (hq : WF q)
    (no : Runs Raw.free (pair x p) (num 0)) :
    Ax (H.pack 4 [x,p,q]) (impS (allS x (impS p q)) (impS p (allS x q))) := by
  have d := idRun (pair (H.pack 4 [x,p,q]) (impS (allS x (impS p q)) (impS p (allS x q))))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  have c := hdRun (tlRun (tlRun l))
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply right
  apply right
  apply right
  apply left
  exact both (same (hdRun d) (three 4 a b c)) (both (compRun b hp) (both (compRun c hq)
    (both (same (compRun (pairRun a b) no) (litRun 0 _))
      (same (tlRun d) (two 3 (two 4 a (two 3 b c)) (two 3 b (two 4 a c)))))))

theorem reflRule (x : M) : Ax (H.pack 5 [x]) (equal x x) := by
  have d := idRun (pair (H.pack 5 [x]) (equal x x))
  have a := hdRun (tlRun (hdRun d))
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply right
  apply right
  apply right
  apply right
  apply left
  exact both (same (hdRun d) (one 5 a)) (same (tlRun d) (two 0 a a))

theorem replaceRule (hp : WF p) (safe : Runs Raw.safe (pair x (pair y p)) (num 1))
    (sub : Runs Raw.subst (pair x (pair y p)) u) :
    Ax (H.pack 6 [x,y,p]) (impS (equal x y) (impS p u)) := by
  have d := idRun (pair (H.pack 6 [x,y,p]) (impS (equal x y) (impS p u)))
  have l := tlRun (hdRun d)
  have a := hdRun l
  have b := hdRun (tlRun l)
  have c := hdRun (tlRun (tlRun l))
  have xy := pairRun a (pairRun b c)
  unfold Ax Raw.ax Raw.logical Raw.LogicCheck.build
  apply left
  apply right
  apply right
  apply right
  apply right
  apply right
  apply right
  exact both (same (hdRun d) (three 6 a b c)) (both (compRun c hp)
    (both (compRun xy safe) (same (tlRun d) (two 3 (two 0 a b) (two 3 c (compRun xy sub))))))

end LTF.B.FromTape.Logical
