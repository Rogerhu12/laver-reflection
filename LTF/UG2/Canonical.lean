import LTF.C.Hilbert

/-! Linear traversal for renaming the binders of large verifier formulas.
The encoding of a scoped formula depends on its ambient arity. Both
copies are compared after replacing every binder by a fresh slot chosen
by depth. The conversion itself is a pair of Hilbert derivations. -/
namespace LTF.UG2.Canonical
open LTF.C.Hilbert LTF.C.Hilbert.Formula
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def put (σ : Nat → Nat) (i k x : Nat) := if x = i then k else σ x

private def free (σ : Nat → Nat) : Formula → Formula
  | .eq i j => eq (σ i) (σ j)
  | .mem i j => mem (σ i) (σ j)
  | .neg p => neg (free σ p)
  | .imp p q => imp (free σ p) (free σ q)
  | .all i p => all i (free (put σ i i) p)

def form (σ : Nat → Nat) (k : Nat) : Formula → Formula
  | .eq i j => eq (σ i) (σ j)
  | .mem i j => mem (σ i) (σ j)
  | .neg p => neg (form σ k p)
  | .imp p q => imp (form σ k p) (form σ k q)
  | .all i p => all k (form (put σ i k) (k+1) p)

private theorem unchanged (p : Formula) : free id p = p := by
  induction p with
  | all i p ih =>
    have e : put id i i = id := by
      funext x
      by_cases e : x = i <;> simp [put, e]
    simp [free, e, ih]
  | _ => simp_all [free]

private def Safe (σ : Nat → Nat) (n k : Nat) :=
  ∀ x, x < n → σ x = x ∨ (n ≤ σ x ∧ σ x < k)

private theorem fixSlot {σ n k} (h : Safe σ n k) (j : Nat) : Safe (put σ j j) n k := by
  intro x hx
  by_cases e : x = j
  · simp [put, e]
  · simpa [put, e] using h x hx

private theorem nextSlot {σ n k} (h : Safe σ n k) (h0 : n ≤ k) (j : Nat) :
    Safe (put σ j k) n (k+1) := by
  intro x hx
  by_cases e : x = j
  · simp [put, e, h0]
  · have a := h x hx
    simp only [put, if_neg e]
    omega

private theorem maxParts {a b c : Nat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by omega

private theorem small {σ n k} {p : Formula} (h : Safe σ n k) (h0 : n ≤ k)
    (u : p.bound ≤ n) : (free σ p).bound ≤ k := by
  induction p generalizing σ with
  | eq x y | mem x y =>
    simp only [bound] at u
    have a := h x (by omega)
    have b := h y (by omega)
    simp only [free, bound]
    omega
  | neg p ih => exact ih h u
  | imp p q ih jh =>
    have a := (maxParts.mp u)
    exact maxParts.mpr ⟨ih h a.1, jh h a.2⟩
  | all j p ih =>
    simp only [bound, maxParts] at u
    exact maxParts.mpr ⟨by omega, ih (fixSlot h j) u.2⟩

private theorem atom {σ n k i x} (h : Safe σ n k) (hi : i < n) (hx : x < n) :
    (if put σ i i x = i then k else put σ i i x) = put σ i k x := by
  have r := h x hx
  by_cases e : x = i
  · simp [put, e]
  · have f : σ x ≠ i := by omega
    simp [put, e, f]

private theorem commute (σ : Nat → Nat) (i j k : Nat) (h : j ≠ i) :
    put (put σ i k) j j = put (put σ j j) i k := by
  funext x
  by_cases e : x = j
  · simp [put, e, h]
  · simp [put, e]

private theorem expose {σ n k i} {p : Formula} (h : Safe σ n k) (hi : i < n)
    (u : p.bound ≤ n) :
    (free (put σ i i) p).change i k = free (put σ i k) p := by
  induction p generalizing σ with
  | eq x y | mem x y =>
    simp only [bound] at u
    simp only [free, change, atom h hi (x:=x) (by omega), atom h hi (x:=y) (by omega)]
  | neg p ih => exact congrArg neg (ih h u)
  | imp p q ih jh =>
    have a := maxParts.mp u
    simp only [free, change, ih h a.1, jh h a.2]
  | all j p ih =>
    have a := maxParts.mp u
    by_cases e : j = i
    · subst j
      have f (y : Nat) : put (put σ i y) i i = put σ i i := by
        funext x
        by_cases e : x = i <;> simp [put, e]
      simp [free, change, f]
    · simp only [free, change, if_neg e, commute σ i j i e, commute σ i j k e]
      exact congrArg (all j) (ih (fixSlot h j) a.2)

private structure Room (p : Formula) (i k : Nat) : Prop where
  fresh : p.occurs k = false
  allow : p.allowed i k = true
  inert : p.change k i = p
  safe : p.allowed k i = true
  gone : (p.change i k).occurs i = false
  back : (p.change i k).allowed k i = true
  undo : (p.change i k).change k i = p

private theorem room {p : Formula} {i k : Nat} (h : p.bound ≤ k) (e : i < k) :
    Room p i k := by
  have ik : i ≠ k := by omega
  have ki : k ≠ i := by omega
  induction p with
  | eq x y | mem x y =>
    simp only [bound] at h
    have xk : x ≠ k := by omega
    have yk : y ≠ k := by omega
    by_cases a : x = i <;> by_cases b : y = i <;>
      constructor <;> simp [change, occurs, allowed, xk, yk, ik, ki, a, b] <;> omega
  | neg p ih =>
    obtain ⟨a,b,c,d,f,g,r⟩ := ih h
    constructor <;> simp only [change, occurs, allowed, a, b, c, d, f, g, r]
  | imp p q ih jh =>
    obtain ⟨a,b,c,d,f,g,r⟩ := ih (maxParts.mp h).1
    obtain ⟨a',b',c',d',f',g',r'⟩ := jh (maxParts.mp h).2
    constructor <;> simp [change, occurs, allowed, a,b,c,d,f,g,r,a',b',c',d',f',g',r']
  | all j p ih =>
    simp only [bound, maxParts] at h
    obtain ⟨a,b,c,d,f,g,r⟩ := ih h.2
    have jk : j ≠ k := by omega
    by_cases y : j = i
    · subst j
      constructor <;> simp [change, occurs, allowed, a,b,c,d,ik]
    · constructor <;> simp [change, occurs, allowed, a,b,c,d,f,g,r,jk,y] <;> omega

variable {p q r s : Formula}

private def flipNeg (u : Seq [] (iff p q)) : Seq [] (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (u.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (u.first.weak.weak.mp Seq.top) Seq.top.weak))

private def arrows (u : Seq [] (iff p q)) (v : Seq [] (iff r s)) :
    Seq [] (iff (imp p r) (imp q s)) := by
  have a : Seq [q,imp p r] (imp p r) := Seq.top.weak
  have b : Seq [p,imp q s] (imp q s) := Seq.top.weak
  exact Seq.pair
    (Seq.intro (Seq.intro (v.first.weak.weak.mp (a.mp (u.second.weak.weak.mp Seq.top)))))
    (Seq.intro (Seq.intro (v.second.weak.weak.mp (b.mp (u.first.weak.weak.mp Seq.top)))))

private def quant {i k : Nat} (h : Room p i k) (u : Seq [] (iff (p.change i k) q)) : Seq [] (iff (all i p) (all k q)) := by
  have a : Seq [all i p] (all i p) := Seq.top
  have x := u.first.weak.mp (a.inst k h.allow)
  have y := Seq.gen k x (by simp [Fresh, occurs, h.fresh])
  have b : Seq [all k q] (all k q) := Seq.top
  have z := Seq.gen k (u.second.weak.mp b.spec) (by simp [Fresh, occurs])
  have hq : Seq [] (imp (all k (p.change i k)) (all i p)) := by
    have c : Seq [all k (p.change i k)] (all k (p.change i k)) := Seq.top
    have d := c.inst i h.back
    rw [h.undo] at d
    exact (Seq.gen i d (by simp [Fresh, occurs, h.gone])).intro
  exact Seq.pair y.intro (hq.weak.mp z).intro

private def normalize {n : Nat} : (p : Formula) → (σ : Nat → Nat) → (k : Nat) →
    Safe σ n k → n ≤ k → p.bound ≤ n → Seq [] (iff (free σ p) (form σ k p))
  | .eq _ _, _, _, _, _, _ => Seq.pair (Seq.self _) (Seq.self _)
  | .mem _ _, _, _, _, _, _ => Seq.pair (Seq.self _) (Seq.self _)
  | .neg p, σ, k, h, h0, u => flipNeg (normalize p σ k h h0 u)
  | .imp p q, σ, k, h, h0, u =>
    arrows (normalize p σ k h h0 (maxParts.mp u).1)
      (normalize q σ k h h0 (maxParts.mp u).2)
  | .all i p, σ, k, h, h0, u => by
    simp only [bound, maxParts] at u
    have a := normalize p (put σ i k) (k+1) (nextSlot h h0 i) (by omega) u.2
    have b := small (fixSlot h i) h0 u.2
    have c := room (i:=i) b (by omega)
    have v : Seq [] (iff ((free (put σ i i) p).change i k)
        (form (put σ i k) (k+1) p)) := by
      rw [expose (i:=i) h (by omega) u.2]
      exact a
    exact quant c v

private def bothWays {n : Nat} (p : Formula) (hp : p.bound ≤ n) :
    Seq [] (iff p (form id n p)) := by
  have h : Safe id n n := fun x _ => Or.inl rfl
  have a := normalize p id n h (Nat.le_refl n) hp
  rw [unchanged] at a
  exact a

def atDepth (n : Nat) (p q : Formula) (hp : p.bound ≤ n) (hq : q.bound ≤ n)
    (e : form id n p = form id n q) : Tree (imp p q) := by
  have a := (bothWays p hp).first
  rw [e] at a
  exact ((bothWays q hq).second.weak.mp (a.weak.mp Seq.top)).intro.proof

def convert (p q : Formula) (hp : p.bound ≤ 512) (hq : q.bound ≤ 512)
    (e : form id 512 p = form id 512 q) : Tree (imp p q) :=
  atDepth 512 p q hp hq e

def convertL (p q : Formula) (hp : p.bound ≤ 1024) (hq : q.bound ≤ 1024)
    (e : form id 1024 p = form id 1024 q) : Tree (imp p q) :=
  atDepth 1024 p q hp hq e

/-- Compute a single Boolean before asking the kernel for equality.
This avoids repeated elaboration of large partial normal forms. -/
def equal : Formula → Formula → Bool
  | .eq i j, .eq a b => i == a && j == b
  | .mem i j, .mem a b => i == a && j == b
  | .neg u, .neg v => equal u v
  | .imp a b, .imp c d => equal a c && equal b d
  | .all i u, .all j v => i == j && equal u v
  | _, _ => false

private theorem equal_iff (a b : Formula) : equal a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [equal]

def check (n : Nat) (a b : Formula) := equal (form id n a) (form id n b)

def verified (a b : Formula) (hp : a.bound ≤ 512) (hq : b.bound ≤ 512)
    (h : check 512 a b = true) : Tree (imp a b) :=
  convert a b hp hq ((equal_iff _ _).mp h)

def verifiedL (a b : Formula) (hp : a.bound ≤ 1024) (hq : b.bound ≤ 1024)
    (h : check 1024 a b = true) : Tree (imp a b) :=
  convertL a b hp hq ((equal_iff _ _).mp h)

end LTF.UG2.Canonical
