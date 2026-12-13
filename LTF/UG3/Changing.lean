import LTF.UG3.AuxBind
import LTF.UG3.Coordinates

/-! Specialized reassignment clauses with arbitrary new value and
    assignment variables. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

private def pushes : Tree (all 3 (calls (push 3))) := by
  have u : Seq [] (all 45 (all 20 (all 31 (all 63 (all 64
      (imp (conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3)))
        (ex 46 (conj (maps 46 6 3) (conj (off 20 45 46) (query 46 20 31)))))))))) :=
    ⟨.generalize 45 (.generalize 20 (.generalize 31 (.generalize 63 (.generalize 64 Four.update))))⟩
  have z : Seq [] (calls (push 3)) := alpha u (by decide +kernel)
  exact .generalize 3 z.proof

private def pulls : Tree (all 3 (calls (pull 3))) := by
  let Γ := [maps 60 6 3,mem 61 6]
  have m : Seq Γ (maps 60 6 3) := Seq.top
  have t : Seq Γ (imp (mem 61 6) (ex 37 ((LevelQuery.unique 60).change 36 61))) :=
    m.first.second.inst 61 (by decide)
  have r : Seq Γ (imp (query 60 61 37) (mem 37 3)) :=
    (m.second.inst 61 (by decide)).inst 37 (by decide)
  have e : Seq Γ (ex 37 (conj (mem 37 3) (query 60 61 37))) := by
    apply Seq.obtainEx (t.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (Seq.pair (r.weak.mp Seq.top.first) Seq.top.first)
  have w : Seq Γ (ex 56 (conj (mem 56 3) (query 60 61 56))) := alpha e (by decide)
  exact .generalize 3 (.generalize 60 (.generalize 61 (.generalize 62
    (.generalize 63 (.generalize 64 w.intro.intro.proof)))))

structure Changes (v : Nat) where
  forward : Tree (calls (push v))
  backward : Tree (calls (pull v))

def changes3 : Changes 3 := ⟨pushes.specSelf,pulls.specSelf⟩
def changes4 : Changes 4 := by
  have a : Seq [] (calls (push 4)) := (Seq.mp.liftTree pushes).inst 4 (by decide)
  have b : Seq [] (calls (pull 4)) := (Seq.mp.liftTree pulls).inst 4 (by decide)
  exact ⟨a.proof,b.proof⟩

variable {Γ : List Formula} {s k v r c x y t : Nat} {p q : Formula}

def changeAll (d : Seq Γ (all x p)) (f : p.occurs y = false)
    (a : p.allowed x y = true) (e : p.change x y = q) : Seq Γ (all y q) := by
  have h : Seq [all x p] (all x p) := Seq.top
  have u : Seq [all x p] q := e ▸ h.inst y a
  have z := Seq.gen y u (by simp [Fresh,occurs,f])
  exact (Seq.mp.liftTree z.intro.proof).mp d

def changeExists (d : Seq Γ (ex x p)) (f : q.occurs x = false)
    (a : q.allowed y x = true) (e : q.change y x = p) : Seq Γ (ex y q) := by
  have h : Seq [ex x p] (ex x p) := Seq.top
  have z := moveEx h (by simp [Fresh,ex,occurs]) f a e
  exact (Seq.mp.liftTree z.intro.proof).mp d

def test (v r s k c t : Nat) := imp (Three.switched v k s t) (query r c t)

def renameTest (d : Seq Γ (all x (test v r s k c x)))
    (hv : v < 10) (hr : r < 10)
    (hx : Auxiliary x) (hy : Auxiliary y) (n : x ≠ y)
    (xs : x ≠ s) (xk : x ≠ k) (xc : x ≠ c)
    (ys : y ≠ s) (yk : y ≠ k) (yc : y ≠ c) :
    Seq Γ (all y (test v r s k c y)) := by
  have v0 : x ≠ v := by unfold Auxiliary at hx; omega
  have v1 : y ≠ v := by unfold Auxiliary at hy; omega
  have r0 : x ≠ r := by unfold Auxiliary at hx; omega
  have r1 : y ≠ r := by unfold Auxiliary at hy; omega
  have h₀ : 20 ≤ x := by unfold Auxiliary at hx; omega
  have h₁ : 20 ≤ y := by unfold Auxiliary at hy; omega
  apply changeAll d
  · simp [test,Three.switched,conj,occurs,mapFree hy n.symm v1,
      offFree hy yk ys n.symm,queryFree h₁ r1 yc n.symm]
  · simp [test,Three.switched,conj,allowed,mapPermits x v x y hy,
      offPermits k s x x y hy,queryHigh r c x x y h₁]
  · simp [test,Three.switched,conj,change,mapSub x v x y hx,offSub k s x x y hx,
      queryChange r c x x y h₀,substAt,v0.symm,r0.symm,xk.symm,xs.symm,xc.symm]

def update {t : Nat} (a : Changes v) (hv : v < 10) (hs : Valid s) (hk : 80 ≤ k)
    (hy : 80 ≤ y) (ts : s < t) (tk : k < t) (ty : y < t)
    (m : Seq Γ (maps s 6 v)) (u : Seq Γ (mem k 6)) (r : Seq Γ (mem y v)) :
    Seq Γ (ex t (branch v s k y t)) := by
  have d := invoke (Seq.mp.liftTree (Δ := Γ) a.forward) (pushUniform hv)
    hs (high hk) (high hy) hs hs
  have f : Auxiliary 57 := by unfold Auxiliary; decide
  have h : Auxiliary t := Or.inr (Or.inr (by omega))
  have es := hs.away 57 (by decide) (by decide)
  have ek : 57 ≠ k := by omega
  have et : 57 ≠ t := by omega
  have ev : 57 ≠ v := by omega
  have ey : 57 ≠ y := by omega
  have l : 20 ≤ t := by omega
  have g : v ≠ t := by omega
  apply changeExists (d.mp (Seq.pair m (Seq.pair u r)))
  · simp [branch,conj,occurs,mapFree f et ev,offFree f ek es et,
      queryFree (by decide : 20 ≤ 57) et ek ey]
  · simp [branch,conj,allowed,mapPermits t v t 57 f,
      offPermits k s t t 57 f,queryHigh t k y t 57 (by decide)]
  · simp [branch,conj,change,mapSub t v t 57 h,offSub k s t t 57 h,
      queryChange t k y t 57 l,substAt,(Nat.ne_of_lt ts),(Nat.ne_of_lt tk),(Nat.ne_of_lt ty),g]

def nameValue (a : Changes v) (hv : v < 10) (hk : 80 ≤ k) (kt : k < y)
    (yt : y < t) (u : Seq Γ (mem k 6)) (m : Seq Γ (maps t 6 v)) :
    Seq Γ (ex y (conj (mem y v) (query t k y))) := by
  have d := invoke (Seq.mp.liftTree (Δ := Γ) a.backward) (pullUniform hv)
    (high (by omega : 80 ≤ t)) (high hk) (high hk) (high hk) (high hk)
  have l : 20 ≤ y := by omega
  have ek : 56 ≠ k := by omega
  have et : 56 ≠ t := by omega
  have ev : 56 ≠ v := by omega
  have ey : 56 ≠ y := by omega
  have g : v ≠ y := by omega
  apply changeExists ((d.mp u).mp m)
  · simp [conj,occurs,ey,ev,queryFree (by decide : 20 ≤ 56) et ek ey]
  · simp [conj,allowed,queryHigh t k y y 56 (by decide)]
  · simp [conj,change,queryChange t k y y 56 l,substAt,(Nat.ne_of_lt kt),(Nat.ne_of_lt yt).symm,g]

end LTF.UG3.Arity
