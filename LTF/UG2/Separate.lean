import LTF.UG2.Relation

/-! Specialize Separation to a written domain and output name.
Do the two substitutions once, while the formula is still abstract. -/
namespace LTF.UG2.Separate
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private theorem outside {p : Formula} {i : Nat} (h : p.bound ≤ i) :
    p.occurs i = false := by
  induction p with
  | eq x y | mem x y =>
    simp only [bound] at h
    have hx : i ≠ x := by omega
    have hy : i ≠ y := by omega
    simp [occurs,hx,hy]
  | neg p ih => exact ih h
  | imp p q ih jh =>
    simp only [bound] at h
    simp [occurs,ih (by omega),jh (by omega)]
  | all j p ih =>
    simp only [bound] at h
    simp [occurs,ih (by omega)]

private theorem inert (p : Formula) (x y : Nat) (h : p.occurs x = false) :
    p.allowed x y = true ∧ p.change x y = p := by
  induction p with
  | eq i j | mem i j =>
    have a : x ≠ i ∧ x ≠ j := by simpa [occurs] using h
    simp [allowed,change,Ne.symm a.1,Ne.symm a.2]
  | neg p ih =>
    have k := ih h
    simp [allowed,change,k.1,k.2]
  | imp p q ih jh =>
    have t : p.occurs x = false ∧ q.occurs x = false := by simpa [occurs] using h
    have a := ih t.1
    have b := jh t.2
    simp [allowed,change,a.1,a.2,b.1,b.2]
  | all i p ih =>
    by_cases e : i = x
    · simp [allowed,change,e]
    · have a : p.occurs x = false := by simpa [occurs,bne,Ne.symm e] using h
      have b := ih a
      simp [allowed,change,bne,e,a,b.1,b.2]

def test (p : Formula) (d s : Nat) :=
  all 0 (iff (mem 0 s) (conj (mem 0 d) p))

private def normalize (p : Formula) (d s u v : Nat)
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) (hd : u < d) (hl : v < d) (hs : d < s)
    (f : p.occurs d = false) (g : p.occurs s = false) (k : p.occurs v = false)
    (h : Seq [] (all d (ex s (test p d s)))) :
    Seq [] (ex v (test p u v)) := by
  have a := inert p d u f
  have b := inert p v s k
  have c : s ≠ u := by omega
  have i : s ≠ d := by omega
  have j : 0 ≠ d := by omega
  have w : 0 ≠ s := by omega
  have z : s ≠ v := by omega
  have ok : (ex s (test p d s)).allowed d u = true := by
    simp [ex,test,iff,conj,allowed,bne,a.1,c,Nat.ne_of_lt hu]
  have e : Seq [] (ex s (test p u s)) := by
    simpa [ex,test,iff,conj,change,a.2,i,j] using h.inst u ok
  let n := all v (neg (test p u v))
  have l : Seq [n,test p u s] n := Seq.top
  have good : (neg (test p u v)).allowed v s = true := by
    simp [test,iff,conj,allowed,bne,b.1,w]
  have m : Seq [n,test p u s] (neg (test p u s)) := by
    simpa [test,iff,conj,change,b.2,hne,Nat.ne_of_lt hv] using l.inst s good
  have free : (ex v (test p u v)).occurs s = false := by
    simp [ex,test,iff,conj,occurs,bne,g,Ne.symm w,z,c]
  exact Seq.obtainEx e (Seq.deny Seq.top.weak m) (by simp [Fresh]) free

def atNames (p : Formula) (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (hd : u < p.domain) (hl : v < p.domain) (k : p.occurs v = false) :
    Tree (ex v (test p u v)) := by
  let t := all p.domain (ex p.subset p.defining)
  have h : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation p))⟩
  exact (normalize p p.domain p.subset u v hu hv hne hd hl (by simp [subset])
    (outside (by unfold domain; omega)) (outside (by unfold subset domain; omega)) k h).proof

def matrixSep (r : Nat → Nat → Formula) (k : (Relation.matrix r 0).occurs 23 = false) :
    Tree (ex 23 (test (Relation.matrix r 0) 62 23)) := by
  have hd : 62 < (Relation.matrix r 0).domain := by
    simp only [Relation.matrix,domain,ex,bound]
    omega
  exact atNames _ 62 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) hd (by omega) k

end LTF.UG2.Separate
