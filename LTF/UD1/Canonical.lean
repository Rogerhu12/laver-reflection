import LTF.U1.Rules

/-! Normalize temporary names in one pass. The two directions are
built from specialization and generalization. In particular a successful
normalization supplies a derivation even in a negative position. -/
namespace LTF.UD1.Canonical
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1

private theorem maxIff {a b c : Nat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by omega

def set (σ : Nat → Nat) (i z : Nat) := fun j => if j = i then z else σ j

def norm (σ : Nat → Nat) (k : Nat) : Formula → Formula
  | eq x y => eq (σ x) (σ y)
  | mem x y => mem (σ x) (σ y)
  | neg a => neg (norm σ k a)
  | imp a b => imp (norm σ k a) (norm σ k b)
  | all i a => all k (norm (set σ i k) (k+1) a)

private theorem changed (p : Formula) (σ : Nat → Nat) (i z k : Nat) (h : p.bound ≤ z) :
    norm σ k (p.change i z) = norm (set σ i (σ z)) k p := by
  induction p generalizing σ k with
  | eq x y | mem x y =>
    by_cases a : x = i <;> by_cases b : y = i <;> simp [change,norm,set,a,b]
  | neg p ih => exact congrArg neg (ih σ k h)
  | imp p q ih jh =>
    obtain ⟨a,b⟩ := maxIff.mp (show max p.bound q.bound ≤ z from h)
    simp only [change,norm,ih σ k a,jh σ k b]
  | all j p ih =>
    obtain ⟨a,b⟩ := maxIff.mp (show max (j+1) p.bound ≤ z from h)
    by_cases e : j = i
    · subst j
      have u : set (set σ i (σ z)) i k = set σ i k := by
        funext x
        by_cases t : x = i <;> simp [set,t]
      simp [change,norm,u]
    have u : set (set σ j k) i (set σ j k z) = set (set σ i (σ z)) j k := by
      have w : z ≠ j := by omega
      funext x
      by_cases t : x = i <;> by_cases r : x = j <;> simp [set,w,t,r] <;> grind
    simp only [change,ite_eq_right e,norm,ih _ _ b,u]

def height : Formula → Nat
  | eq _ _ | mem _ _ => 1
  | neg a | all _ a => height a + 1
  | imp a b => max (height a) (height b) + 1

theorem movedHeight (p : Formula) (i z : Nat) : height (p.change i z) = height p := by
  induction p with
  | all j p ih => by_cases e : j = i <;> simp [change,height,e,ih]
  | _ => simp_all [height,change]

private theorem vacant (p : Formula) (i z : Nat) (h : p.bound ≤ z) :
    p.occurs z = false ∧ p.allowed i z = true ∧ p.allowed z i = true ∧
      p.change z i = p := by
  induction p with
  | eq x y | mem x y =>
    simp only [Formula.bound] at h
    have a : z ≠ x := by omega
    have b : z ≠ y := by omega
    simp [occurs,allowed,change,a,b,Ne.symm a,Ne.symm b]
  | neg p ih =>
    obtain ⟨a,b,c,d⟩ := ih h
    simp [occurs,allowed,change,a,b,c,d]
  | imp p q ih jh =>
    simp only [Formula.bound,maxIff] at h
    obtain ⟨a,b,c,d⟩ := ih h.1
    obtain ⟨e,f,g,k⟩ := jh h.2
    simp [occurs,allowed,change,a,b,c,d,e,f,g,k]
  | all j p ih =>
    simp only [Formula.bound,maxIff] at h
    obtain ⟨a,b,c,d⟩ := ih h.2
    have e : j ≠ z := by omega
    simp [occurs,allowed,change,a,b,c,d,e]

private theorem returns (p : Formula) (i z : Nat) (h : p.bound ≤ z) :
    (p.change i z).occurs i = false ∧ (p.change i z).allowed z i = true ∧
    (p.change i z).change z i = p ∧ (p.change i z).bound ≤ z+1 := by
  by_cases e : i = z
  · subst i
    simp [self_allowed,(vacant p z z h).1,Nat.le_trans h (Nat.le_succ _)]
  induction p with
  | eq x y | mem x y =>
    simp only [Formula.bound] at h
    have a : x ≠ z := by omega
    have b : y ≠ z := by omega
    by_cases f : x = i <;> by_cases g : y = i <;>
      simp [change,occurs,allowed,Formula.bound,f,g,e,a,b] <;> omega
  | neg p ih =>
    obtain ⟨a,b,c,d⟩ := ih h
    exact ⟨a,b,congrArg neg c,d⟩
  | imp p q ih jh =>
    simp only [Formula.bound,maxIff] at h
    obtain ⟨a,b,c,d⟩ := ih h.1
    obtain ⟨u,v,w,x⟩ := jh h.2
    simp [change,occurs,allowed,b,c,a,u,v,w,Formula.bound,maxIff,d,x]
  | all j p ih =>
    simp only [Formula.bound,maxIff] at h
    have f : j ≠ z := by omega
    obtain ⟨a,b,c,d⟩ := ih h.2
    by_cases g : j = i
    · obtain ⟨u,_,v,w⟩ := vacant p i z h.2
      simp [change,occurs,allowed,g,e,u,v,w,Formula.bound] <;> omega
    simp [change,occurs,allowed,g,f,a,b,c,d,Formula.bound] <;> omega

structure Both (p q : Formula) where
  forward : Rule p q
  backward : Rule q p

variable {p q a b : Formula}
private def refl (p : Formula) : Both p p :=
  ⟨(Seq.self (Γ:=[]) p).proof,(Seq.self (Γ:=[]) p).proof⟩

private def contra (s : Rule p q) : Rule (neg q) (neg p) := by
  have a : Seq [p,neg q] q := (Seq.mp.liftTree s).mp Seq.top
  exact (Seq.deny a Seq.top.weak).intro.proof

private def arrow (s : Rule a p) (t : Rule q b) : Rule (imp p q) (imp a b) := by
  have u : Seq [a,imp p q] p := (Seq.mp.liftTree s).mp Seq.top
  have w : Seq [a,imp p q] (imp p q) := Seq.top.weak
  exact ((Seq.mp.liftTree t).mp (w.mp u)).intro.intro.proof

private def switch (i z : Nat) (h : p.bound ≤ z) :
    Both (all i p) (all z (p.change i z)) := by
  obtain ⟨a,u,_⟩ := vacant p i z h
  obtain ⟨b,v,e,_⟩ := returns p i z h
  have x : Seq [all i p] (all i p) := Seq.top
  have y : Seq [all z (p.change i z)] (all z (p.change i z)) := Seq.top
  have t := y.inst i v
  rw [e] at t
  exact ⟨(Seq.gen z (x.inst z u) (by simp [Fresh,occurs,a])).intro.proof,
    (Seq.gen i t (by simp [Fresh,occurs,b])).intro.proof⟩

def normalize (n z : Nat) (p : Formula) (s : height p ≤ n) (h : p.bound ≤ z) :
    Both p (norm id z p) := by
  induction n generalizing p z with
  | zero => cases p <;> simp [height] at s
  | succ n ih =>
    cases p with
    | eq _ _ | mem _ _ => exact refl _
    | neg p =>
      have d := ih z p (Nat.le_of_succ_le_succ s) h
      exact ⟨contra d.backward,contra d.forward⟩
    | imp p q =>
      change max (height p) (height q) + 1 ≤ n + 1 at s
      replace s := maxIff.mp (Nat.le_of_succ_le_succ s)
      simp only [Formula.bound,maxIff] at h
      have x := ih z p s.1 h.1
      have y := ih z q s.2 h.2
      exact ⟨arrow x.backward y.forward,arrow x.forward y.backward⟩
    | all i p =>
      have m := (maxIff.mp (show max (i+1) p.bound ≤ z from h)).2
      have u := switch (p:=p) i z m
      have v := ih (z+1) (p.change i z)
        (by rw [movedHeight]; exact Nat.le_of_succ_le_succ s) (returns p i z m).2.2.2
      rw [changed p id i z (z+1) m] at v
      exact ⟨cut u.forward (underAll z v.forward),cut (underAll z v.backward) u.backward⟩

def convert (p q : Formula) (hp : height p ≤ 300) (hq : height q ≤ 300)
    (bp : p.bound ≤ 300) (bq : q.bound ≤ 300)
    (e : norm id 300 p = norm id 300 q) : Rule p q := by
  have d := (normalize 300 300 p hp bp).forward
  rw [e] at d
  exact cut d (normalize 300 300 q hq bq).backward

#print axioms convert
end LTF.UD1.Canonical
