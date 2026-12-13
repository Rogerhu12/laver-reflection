import LTF.C.Minimum

/-! A single traversal for checking alpha equivalence of large formulas.
Each binder gets a fresh name at its depth. The environment overwrites
shadowed entries. Normalization is justified by Hilbert derivations in
both directions, including below negation and on the left of an arrow. -/
namespace LTF.C.Hilbert.FastAlpha
open Formula

private theorem maxle {i j k : Nat} : max i j ≤ k ↔ i ≤ k ∧ j ≤ k := by omega

private def upd (ρ : Nat → Nat) (i n x : Nat) := if x = i then n else ρ x

def norm (n : Nat) (ρ : Nat → Nat) : Formula → Formula
  | eq i j => eq (ρ i) (ρ j)
  | mem i j => mem (ρ i) (ρ j)
  | neg p => neg (norm n ρ p)
  | imp p q => imp (norm n ρ p) (norm n ρ q)
  | all i p => all n (norm (n+1) (upd ρ i n) p)

private theorem absent (p : Formula) (n x : Nat) (ρ : Nat → Nat)
    (h : x < n) (b : ∀ j, ρ j ≠ x) : (norm n ρ p).occurs x = false := by
  induction p generalizing n ρ with
  | eq i j | mem i j => simp [norm,occurs,Ne.symm (b i),Ne.symm (b j)]
  | neg p ih => exact ih _ _ h b
  | imp p q ih jh => simp [norm,occurs,ih n ρ h b,jh n ρ h b]
  | all i p ih =>
    have f : ∀ j, upd ρ i n j ≠ x := by
      intro j
      by_cases e : j = i <;> simp [upd,e,b,Nat.ne_of_gt h]
    simp [norm,occurs,ih (n+1) (upd ρ i n) (by omega) f]

private theorem changed (p : Formula) (i z n : Nat) (ρ : Nat → Nat) (h : p.bound ≤ z) :
    norm n ρ (p.change i z) = norm n (upd ρ i (ρ z)) p := by
  induction p generalizing n ρ with
  | eq x y | mem x y =>
    by_cases a : x = i <;> by_cases b : y = i <;> simp [norm,change,upd,a,b]
  | neg p ih => simp only [change,norm,ih n ρ h]
  | imp p q ih jh =>
    simp only [Formula.bound,maxle] at h
    simp only [change,norm,ih n ρ h.1,jh n ρ h.2]
  | all k p ih =>
    simp only [Formula.bound,maxle] at h
    have f : z ≠ k := by omega
    by_cases e : k = i
    · subst k
      have u : upd (upd ρ i (ρ z)) i n = upd ρ i n := by
        funext t
        by_cases d : t = i <;> simp [upd,d]
      simp [change,norm,u]
    · have u : upd (upd ρ k n) i (upd ρ k n z) = upd (upd ρ i (ρ z)) k n := by
        funext t
        by_cases d : t = i
        · subst t
          simp [upd,f,Ne.symm e]
        · simp [upd,d]
      have t : (if k = i then p else p.change i z) = p.change i z := by simp [e]
      simp only [change,t,norm,ih (n+1) (upd ρ k n) h.2,u]

private theorem valid (p : Formula) (i n : Nat) (b : p.bound ≤ n) :
    p.allowed n i = true ∧ p.change n i = p ∧ p.allowed i n = true ∧
    (p.change i n).bound ≤ n+1 ∧ (p.change i n).allowed n i = true ∧
    (p.change i n).change n i = p := by
  induction p with
  | eq x y | mem x y =>
    simp only [Formula.bound] at b
    have a : x ≠ n := by omega
    have c : y ≠ n := by omega
    by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [allowed,change,Formula.bound,hx,hy,a,c] <;> omega
  | neg p ih =>
    obtain ⟨a,c,d,e,f,g⟩ := ih b
    simp [allowed,change,Formula.bound,a,c,d,e,f,g]
  | imp p q ih jh =>
    simp only [Formula.bound,maxle] at b
    obtain ⟨a,c,d,e,f,g⟩ := ih b.1
    obtain ⟨u,v,w,t,r,s⟩ := jh b.2
    simp [allowed,change,Formula.bound,maxle,a,c,d,e,f,g,u,v,w,t,r,s]
  | all x p ih =>
    simp only [Formula.bound,maxle] at b
    have xn : x ≠ n := by omega
    have nf := p.above b.2
    obtain ⟨a,c,d,e,f,g⟩ := ih b.2
    by_cases t : x = i
    · subst x
      simp [allowed,change,Formula.bound,maxle,xn,nf,a,c,d,bne] <;> omega
    · simp [allowed,change,Formula.bound,maxle,xn,t,nf,a,c,d,e,f,g,bne] <;> omega

private def depth : Formula → Nat
  | eq _ _ | mem _ _ => 1
  | neg p | all _ p => depth p + 1
  | imp p q => max (depth p) (depth q) + 1

private theorem depth_change (p : Formula) (i n : Nat) :
    depth (p.change i n) = depth p := by
  induction p with
  | eq _ _ | mem _ _ => rfl
  | neg _ ih => simp [depth,change,ih]
  | imp _ _ ih jh => simp [depth,change,ih,jh]
  | all x _ ih => by_cases e : x = i <;> simp [depth,change,ih,e]

private def self (p : Formula) : Tree (iff p p) :=
  (Seq.pair (Seq.self (Γ:=[]) p) (Seq.self p)).proof

private def negCongr {p q : Formula} (d : Tree (iff p q)) :
    Tree (iff (neg p) (neg q)) := by
  have a : Seq [neg p] (iff p q) := Seq.mp.liftTree d
  have b : Seq [neg q] (iff p q) := Seq.mp.liftTree d
  have f : Seq [neg p] (neg q) := Seq.deny (a.second.weak.mp Seq.top) Seq.top.weak
  have r : Seq [neg q] (neg p) := Seq.deny (b.first.weak.mp Seq.top) Seq.top.weak
  exact (Seq.pair f.intro r.intro).proof

private def impCongr {p q r s : Formula} (a : Tree (iff p q)) (b : Tree (iff r s)) :
    Tree (iff (imp p r) (imp q s)) := by
  have u : Seq [q,imp p r] (imp p r) := Seq.top.weak
  have v : Seq [p,imp q s] (imp q s) := Seq.top.weak
  have f := (Seq.mp.liftTree b).first.mp (u.mp ((Seq.mp.liftTree a).second.mp Seq.top))
  have g := (Seq.mp.liftTree b).second.mp (v.mp ((Seq.mp.liftTree a).first.mp Seq.top))
  exact (Seq.pair f.intro.intro g.intro.intro).proof

private def allCongr {p : Formula} {i n : Nat} (lt : i < n) (b : p.bound ≤ n)
    (d : Tree (iff (p.change i n) (norm (n+1) id (p.change i n)))) :
    Tree (iff (all i p) (norm n id (all i p))) := by
  let u := norm (n+1) (upd id i n) p
  have t : Tree (iff (p.change i n) u) := by
    rw [changed p i n (n+1) id b] at d
    exact d
  obtain ⟨_,_,f,_,r,v⟩ := valid p i n b
  have h : Seq [all i p] (all i p) := Seq.top
  have c : Seq [all i p] u := (Seq.mp.liftTree t).first.mp (h.inst n f)
  have a := Seq.gen n c (by simp [Fresh,occurs,p.above b])
  have k : Seq [all n u] (all n u) := Seq.top
  have s := (Seq.mp.liftTree t).second.mp k.spec
  have m := (Seq.gen n s (by simp [Fresh,occurs])).inst i r
  rw [v] at m
  have e : u.occurs i = false := by
    apply absent p (n+1) i (upd id i n) (by omega)
    intro j
    by_cases y : j = i <;> simp [upd,y,Nat.ne_of_gt lt]
  have w := Seq.gen i m (by simp [Fresh,occurs,e])
  exact (Seq.pair a.intro w.intro).proof

private def derive (k n : Nat) (p : Formula) (h : p.bound ≤ n) (s : depth p ≤ k) :
    Tree (iff p (norm n id p)) := by
  induction k generalizing n p with
  | zero => cases p <;> simp [depth] at s
  | succ k ih =>
    cases p with
    | eq i j => exact self (eq i j)
    | mem i j => exact self (mem i j)
    | neg p =>
      simp only [depth] at s
      exact negCongr (ih n p h (by omega))
    | imp p q =>
      simp only [depth] at s
      simp only [Formula.bound,maxle] at h
      exact impCongr (ih n p h.1 (by omega)) (ih n q h.2 (by omega))
    | all i p =>
      simp only [depth] at s
      simp only [Formula.bound,maxle] at h
      have b := (valid p i n h.2).2.2.2.1
      exact allCongr (i:=i) (n:=n) (by omega) h.2
        (ih (n+1) (p.change i n) b (by rw [depth_change] <;> omega))

def sound (n : Nat) (p q : Formula) (hp : p.bound ≤ n) (hq : q.bound ≤ n)
    (e : norm n id p = norm n id q) : Tree (imp p q) := by
  have a : Seq [p] (iff p (norm n id p)) :=
    Seq.mp.liftTree (derive (depth p) n p hp (Nat.le_refl _))
  have b : Seq [p] (iff q (norm n id q)) :=
    Seq.mp.liftTree (derive (depth q) n q hq (Nat.le_refl _))
  rw [e] at a
  exact (b.second.mp (a.first.mp Seq.top)).intro.proof

def agrees (n : Nat) (p q : Formula) : Prop :=
  p.bound ≤ n ∧ q.bound ≤ n ∧ norm n id p = norm n id q

instance (n : Nat) (p q : Formula) : Decidable (agrees n p q) := by
  unfold agrees
  infer_instance

def convert (n : Nat) (p q : Formula) (e : agrees n p q) : Tree (imp p q) :=
  sound n p q e.1 e.2.1 e.2.2

#print axioms convert
end LTF.C.Hilbert.FastAlpha
