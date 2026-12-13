import LTF.C.Stage
import LTF.C.PairExt
import LTF.C.Alpha

/-! A visible product has a unique output among all clean relations.
Closure supplies a carrier witness. The uniqueness test also compares
potential outputs outside the carrier. -/
namespace LTF.C.Hilbert.ProductTotal
open Formula
open Height (clean D tests cell inSquare)
open Stage (mul elt)

private def pairIn := conj (elt 110) (elt 111)
def acts (r : Formula) (t : Nat) := conj (clean t) (tests D (iff (cell t) r))
def law (p : Formula) := all 110 (all 111 (imp pairIn (all 112 (iff (mul 110 111 112) p))))
def onCarrier (p : Formula) := all 110 (all 111 (imp pairIn (ex 112 (conj (elt 112) p))))
def deterministic (p q : Formula) := all 110 (all 111 (imp pairIn
  (all 112 (all 113 (imp p (imp q (eq 112 113)))))))

private def compare : Tree (imp (clean 112) (imp (clean 113)
    (imp (tests D (iff (cell 112) (cell 113))) (eq 112 113)))) := by
  let c := Tree.generalize 47 (Tree.generalize 48 PairExt.compare)
  exact (((Seq.mp.liftTree (Δ:=[]) c).inst 112 (by decide)).inst 113 (by decide)).proof

def single (r : Formula) : Tree (deterministic (acts r 112) (acts r 113)) := by
  let Γ := [acts r 113,acts r 112]
  have a : Seq Γ (acts r 112) := Seq.top.weak
  have b : Seq Γ (acts r 113) := Seq.top
  have v : Seq Γ (tests D (iff (cell 112) (cell 113))) := by
    apply Seq.gen 15 _ (by simp [Fresh,Γ,acts,conj,tests,occurs,
      show (clean 112).occurs 15 = false by decide,show (clean 113).occurs 15 = false by decide])
    apply Seq.gen 16 _ (by simp [Fresh,Γ,acts,conj,tests,occurs,
      show (clean 112).occurs 16 = false by decide,show (clean 113).occurs 16 = false by decide])
    apply Seq.intro
    have t : Seq (inSquare D::Γ) (inSquare D) := Seq.top
    have x := a.second.spec.spec.weak.mp t
    have y := b.second.spec.spec.weak.mp t
    exact Seq.pair (Seq.intro (y.second.weak.mp (x.first.weak.mp Seq.top)))
      (Seq.intro (x.second.weak.mp (y.first.weak.mp Seq.top)))
  have e := (((Seq.mp.liftTree compare).mp a.first).mp b.first).mp v
  have d := Tree.generalize 112 (Tree.generalize 113 e.intro.intro.proof)
  exact Tree.generalize 110 (Tree.generalize 111 (Tree.mp (.leaf (.const _ pairIn)) d))

private def value := conj (elt 112) (conj (mul 110 111 112)
  (all 113 (imp (mul 110 111 113) (eq 112 113))))
private def target := all 110 (all 111 (imp pairIn (ex 112 value)))
private def ctx (p q : Formula) := [pairIn,deterministic p q,onCarrier p,law p]

private theorem freshOut (p q : Formula) (h : p.occurs 113 = false) :
    Fresh 113 (conj (elt 112) p::ctx p q) := by
  simp [Fresh,ctx,deterministic,law,onCarrier,pairIn,conj,ex,Formula.iff,occurs,
    Stage.elt,Stage.carrier,h,show (mul 110 111 112).occurs 113 = false by decide]

private def point (p q : Formula) (h : p.occurs 113 = false)
    (a : p.allowed 112 113 = true) (b : p.change 112 113 = q) :
    Seq (ctx p q) (ex 112 value) := by
  have l : Seq (ctx p q) (law p) := Seq.top.weak.weak.weak
  have c : Seq (ctx p q) (onCarrier p) := Seq.top.weak.weak
  have s : Seq (ctx p q) (deterministic p q) := Seq.top.weak
  have u := l.spec.spec.mp Seq.top
  have d := (s.spec.spec.mp Seq.top).spec.spec
  have v : Seq (ctx p q) (iff (mul 110 111 113) q) := by
    have k : (iff (mul 110 111 112) p).allowed 112 113 = true := by
      simp [Formula.iff,conj,allowed,a,show (mul 110 111 112).allowed 112 113 = true by decide]
    have v₀ : Seq (ctx p q) (iff (mul 110 111 113) (p.change 112 113)) := u.inst 113 k
    rw [b] at v₀
    exact v₀
  apply Seq.obtainEx (c.spec.spec.mp Seq.top) _ (by
    simp [Fresh,ctx,pairIn,deterministic,law,onCarrier,conj,ex,occurs,Stage.elt,Stage.carrier]) (by decide)
  let Γ := conj (elt 112) p::ctx p q
  have x : Seq Γ (conj (elt 112) p) := Seq.top
  have e : Seq Γ (all 113 (imp (mul 110 111 113) (eq 112 113))) := by
    apply Seq.gen 113 _ (freshOut p q h)
    exact Seq.intro ((d.weak.mp x.second).weak.mp (v.first.weak.weak.mp Seq.top))
  exact Seq.witness 112 (Seq.pair x.first (Seq.pair (u.spec.second.weak.mp x.second) e))

def total (p q : Formula) (h : p.occurs 113 = false)
    (a : p.allowed 112 113 = true) (b : p.change 112 113 = q) :
    Tree (imp (law p) (imp (onCarrier p) (imp (deterministic p q) Stage.total))) := by
  have u := Seq.gen 111 (point p q h a b).intro (by
    simp [Fresh,deterministic,onCarrier,law,occurs])
  have v := Seq.gen 110 u (by simp [Fresh,deterministic,onCarrier,law,occurs])
  have w : Seq [deterministic p q,onCarrier p,law p] Stage.total := Alpha.convert v (by decide +kernel)
  exact w.intro.intro.intro.proof

def assemble (r : Formula) (h : (acts r 112).occurs 113 = false)
    (a : (acts r 112).allowed 112 113 = true)
    (b : (acts r 112).change 112 113 = acts r 113) :
    Tree (imp (law (acts r 112)) (imp (onCarrier (acts r 112)) Stage.total)) := by
  let Γ := [onCarrier (acts r 112),law (acts r 112)]
  have l : Seq Γ (law (acts r 112)) := Seq.top.weak
  have d := ((Seq.mp.liftTree (total _ _ h a b)).mp l).mp Seq.top
  exact (d.mp (Seq.mp.liftTree (single r))).intro.intro.proof

#check single
#print axioms single
#check assemble
#print axioms assemble
end LTF.C.Hilbert.ProductTotal
