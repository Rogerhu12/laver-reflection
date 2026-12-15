import LTF.B.FromTape.WitnessIndex

/-! Compile equality of the free-name-preserving index forms to a
closed implication in the checked Hilbert calculus. -/
namespace LTF.B.FromTape.Body.Witness.Index
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

private theorem unused (p : Formula) (z i : Nat) (h : p.bound ≤ z) :
    p.occurs z = false ∧ p.allowed z i = true ∧ p.change z i = p := by
  induction p with
  | eq x y | mem x y =>
    rw [bound] at h
    have a : x ≠ z := by omega
    have b : y ≠ z := by omega
    simp [occurs,allowed,change,a,b,Ne.symm a,Ne.symm b]
  | neg p a =>
    obtain ⟨f,g,k⟩ := a h
    simp [occurs,allowed,change,f,g,k]
  | imp p q a b =>
    rw [bound] at h
    obtain ⟨f,g,k⟩ := a (by omega)
    obtain ⟨f',g',k'⟩ := b (by omega)
    simp [occurs,allowed,change,f,g,k,f',g',k']
  | all j p a =>
    rw [bound] at h
    obtain ⟨f,g,k⟩ := a (by omega)
    have hz : j ≠ z := by omega
    simp [occurs,allowed,change,f,g,k,hz]

private theorem back (a i z : Nat) (h : a < z) :
    (if (if a = i then z else a) = z then i else (if a = i then z else a)) = a := by
  by_cases e : a = i <;> simp [e,Nat.ne_of_lt h]

private theorem reversible (p : Formula) (i z : Nat) (h : p.bound ≤ z) :
    p.allowed i z = true ∧ (p.change i z).allowed z i = true ∧
      (p.change i z).change z i = p := by
  induction p with
  | eq x y | mem x y =>
    rw [bound] at h
    refine ⟨rfl,rfl,?_⟩
    simp only [change]
    congr 1
    · exact back x i z (by omega)
    · exact back y i z (by omega)
  | neg p a =>
    obtain ⟨f,g,k⟩ := a h
    simp [allowed,change,f,g,k]
  | imp p q a b =>
    rw [bound] at h
    obtain ⟨f,g,k⟩ := a (by omega)
    obtain ⟨f',g',k'⟩ := b (by omega)
    simp [allowed,change,f,g,k,f',g',k']
  | all j p a =>
    rw [bound] at h
    have hz : j ≠ z := by omega
    by_cases e : j = i
    · subst j
      obtain ⟨f,g,k⟩ := unused p z i (by omega)
      simp [allowed,change,hz,f,g,k]
    · obtain ⟨f,g,k⟩ := a (by omega)
      simp [allowed,change,hz,e,f,g,k]

private def height : Formula → Nat
  | .eq .. | .mem .. => 1
  | .neg p | .all _ p => height p + 1
  | .imp p q => max (height p) (height q) + 1

private theorem positive (p : Formula) : 0 < height p := by
  cases p <;> simp [height]

private theorem heightChange (p : Formula) (i z : Nat) :
    height (p.change i z) = height p := by
  induction p with
  | all j p a => by_cases h : j = i <;> simp [change,height,h,a]
  | _ => simp_all [change,height]

private def bind {p q : Formula} {i j z : Nat}
    (f : (all i p).occurs j = false) (hp : p.bound ≤ z) (hq : q.bound ≤ z)
    (hi : i < z) (d : Arrow (p.change i z) (q.change j z)) :
    Arrow (all i p) (all j q) := by
  have a : Seq [all i p] (all i p) := Seq.top
  have free := (unused (all i p) z i (by rw [bound]; omega)).1
  have r := (Seq.mp.liftTree d).mp (a.inst z (reversible p i z hp).1)
  have g := Seq.gen z r (by simp [Fresh,free])
  obtain ⟨_,safe,restore⟩ := reversible q j z hq
  have y : Seq [all i p] q := restore ▸ g.inst j safe
  exact (Seq.gen j y (by simp [Fresh,f])).intro.proof

private def soundAt (k : Nat) (p q : Formula) (small : height p + height q ≤ k)
    (e : indices id p = indices id q) : Arrow p q := by
  induction k generalizing p q with
  | zero =>
    have h := positive p
    exact False.elim (by omega)
  | succ k ih =>
    cases p <;> cases q <;> simp [indices] at e
    case eq.eq x y a b =>
      obtain ⟨rfl,rfl⟩ := e
      exact same _
    case mem.mem x y a b =>
      obtain ⟨rfl,rfl⟩ := e
      exact same _
    case neg.neg a b =>
      simp only [height] at small
      exact negate (ih b a (by omega) e.symm)
    case imp.imp a b c d =>
      simp only [height] at small
      exact contraCov (ih c a (by omega) e.1.symm) (ih b d (by omega) e.2)
    case all.all i a j b =>
      let z := max (max a.bound b.bound) (i+1)
      have ha : a.bound ≤ z := by unfold z; omega
      have hb : b.bound ≤ z := by unfold z; omega
      have hi : i < z := by unfold z; omega
      simp only [height] at small
      have d := ih (a.change i z) (b.change j z)
        (by rw [heightChange,heightChange]; omega) (openSame e z ha hb)
      exact bind (absent e) ha hb hi d

def sound {p q : Formula} (e : indices id p = indices id q) : Arrow p q :=
  soundAt (height p + height q) p q (Nat.le_refl _) e

#print axioms sound

end LTF.B.FromTape.Body.Witness.Index
