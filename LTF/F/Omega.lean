import LTF.F.Readback

/-! Comparing the named numbers with the interpreted natural numbers.
This is a model argument. Induction is requested just for three graph
comparisons and the row of bottom names. -/

namespace LTF.F.Omega
open Bounded
variable {N M R C J : Type} {A : Ops N} {I : Ops M}
  {run : Nat → R → Prop} {v : R → N → Nat}

structure Rec (A : Ops N) : Prop where
  addZ : ∀ x, A.add x A.zero = x
  addS : ∀ x y, A.add x (A.succ y) = A.succ (A.add x y)
  mulZ : ∀ x, A.mul x A.zero = A.zero
  mulS : ∀ x y, A.mul x (A.succ y) = A.add (A.mul x y) x
  powZ : ∀ x, A.pow x A.zero = A.succ A.zero
  powS : ∀ x y, A.pow x (A.succ y) = A.mul (A.pow x y) x

theorem agree (h : Laws A run v) (many : ∀ k, ∃ r, run k r) (x y : N)
    (eq : Stable run (fun r => v r x = v r y)) : x = y := by
  obtain ⟨k,hk⟩ := joint eq (h.eq x y)
  obtain ⟨r,hr⟩ := many k
  have e := hk k (Nat.le_refl k) r hr
  exact e.2.mp e.1

theorem arithmetic (h : Laws A run v) (many : ∀ k, ∃ r, run k r) : Rec A where
  addZ x := by
    apply agree h many
    exact both (h.add x A.zero) h.zero (fun _ e z => by rw [e,z,Nat.add_zero])
  addS x y := by
    apply agree h many
    refine both (joint (h.add x (A.succ y)) (h.succ y))
      (joint (h.succ (A.add x y)) (h.add x y)) ?_
    intro r l u
    rw [l.1,l.2,u.1,u.2,Nat.add_succ]
  mulZ x := by
    apply agree h many
    exact both (h.mul x A.zero) h.zero (fun _ e z => by rw [e,z,Nat.mul_zero])
  mulS x y := by
    apply agree h many
    refine both (joint (h.mul x (A.succ y)) (h.succ y))
      (joint (h.add (A.mul x y) x) (h.mul x y)) ?_
    intro r l u
    rw [l.1,l.2,u.1,u.2,Nat.mul_succ]
  powZ x := by
    apply agree h many
    exact three (h.pow x A.zero) h.zero (h.succ A.zero)
      (fun _ e z s => by rw [e,s,z,Nat.pow_zero])
  powS x y := by
    apply agree h many
    refine both (joint (h.pow x (A.succ y)) (h.succ y))
      (joint (h.mul (A.pow x y) x) (h.pow x y)) ?_
    intro r l u
    rw [l.1,l.2,u.1,u.2,Nat.pow_succ]

/-- M ranges over the natural numbers of a level. A row is a code
in that level. The last field applies only to coded rows. -/
structure Bottom (A : Ops N) (I : Ops M) (U : Type) where
  embed : N → M
  mem : M → U → Prop
  row : U
  exactRow : ∀ y, mem y row ↔ ∃ x, embed x = y
  z : embed A.zero = I.zero
  s : ∀ x, embed (A.succ x) = I.succ (embed x)
  lt : ∀ x y, I.lt (embed x) (embed y) ↔ A.lt x y
  induction : ∀ u, mem I.zero u →
    (∀ y, mem y u → mem (I.succ y) u) → ∀ y, mem y u

variable {U : Type}
namespace Bottom
variable (B : Bottom A I U)

theorem onto (y : M) : ∃ x, B.embed x = y := by
  apply (B.exactRow y).mp
  refine B.induction B.row ((B.exactRow _).mpr ⟨_,B.z⟩) ?_ y
  intro a ha
  obtain ⟨x,rfl⟩ := (B.exactRow a).mp ha
  exact (B.exactRow _).mpr ⟨_,B.s x⟩

theorem injective (h : Laws A run v) (many : ∀ k, ∃ r, run k r)
    {x y : N} (he : B.embed x = B.embed y) : x = y := by
  have e : A.lt x y ↔ A.lt y x := by
    rw [← B.lt x y, ← B.lt y x, he]
  apply agree h many
  refine both (h.lt x y) (h.lt y x) ?_
  intro r xy yx
  have equiv := xy.trans (e.trans yx.symm)
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun hlt => Nat.lt_asymm hlt (equiv.mpr hlt)))
    (Nat.le_of_not_gt (fun hlt => Nat.lt_asymm hlt (equiv.mp hlt)))

def steps (E : Short.Tests C J) (f : N → N → N) (g : M → M → M) :=
  ∀ x, Short.Task E A.zero (fun i j => A.succ i = j)
    (fun y => B.embed (f x y) = g (B.embed x) (B.embed y))

structure Comparisons (E : Short.Tests C J) where
  add : B.steps E A.add I.add
  mul : B.steps E A.mul I.mul
  pow : B.steps E A.pow I.pow

structure Maps : Prop where
  add : ∀ x y, B.embed (A.add x y) = I.add (B.embed x) (B.embed y)
  mul : ∀ x y, B.embed (A.mul x y) = I.mul (B.embed x) (B.embed y)
  pow : ∀ x y, B.embed (A.pow x y) = I.pow (B.embed x) (B.embed y)

theorem maps {E : Short.Tests C J} (L : Rec A) (H : Rec I) (q : B.Comparisons E) :
    B.Maps := by
  have a (x y : N) : B.embed (A.add x y) = I.add (B.embed x) (B.embed y) := by
    refine Short.induce (q.add x) ?_ ?_ y
    · rw [L.addZ,B.z,H.addZ]
    · rintro i j rfl ih
      rw [L.addS,B.s,ih,B.s,H.addS]
  have m (x y : N) : B.embed (A.mul x y) = I.mul (B.embed x) (B.embed y) := by
    refine Short.induce (q.mul x) ?_ ?_ y
    · rw [L.mulZ,B.z,H.mulZ]
    · rintro i j rfl ih
      rw [L.mulS,a,ih,B.s,H.mulS]
  refine ⟨a,m,?_⟩
  intro x y
  refine Short.induce (q.pow x) ?_ ?_ y
  · rw [L.powZ,B.s,B.z,H.powZ]
  · rintro i j rfl ih
    rw [L.powS,m,ih,B.s,H.powS]

theorem pushEq (x : N) (e : Nat → N) :
    B.embed ∘ push x e = push (B.embed x) (B.embed ∘ e) := by
  funext i
  cases i <;> rfl

theorem mapTerm (f : B.Maps) (e : Nat → N) (t : Tm) :
    B.embed (term A e t) = term I (B.embed ∘ e) t := by
  induction t with
  | var => rfl
  | zero => exact B.z
  | succ t ih => rw [term,term,B.s,ih]
  | add s t ih jh => rw [term,term,f.add,ih,jh]
  | mul s t ih jh => rw [term,term,f.mul,ih,jh]
  | pow s t ih jh => rw [term,term,f.pow,ih,jh]

theorem mapTruth (f : B.Maps)
    (inj : ∀ {x y}, B.embed x = B.embed y → x = y) (e : Nat → N) (p : Bounded.B) :
    truth I p (B.embed ∘ e) ↔ truth A p e := by
  induction p generalizing e with
  | eq t u =>
    rw [truth,truth,← B.mapTerm f,← B.mapTerm f]
    exact ⟨inj,congrArg B.embed⟩
  | lt t u => rw [truth,truth,← B.mapTerm f,← B.mapTerm f,B.lt]
  | neg p ih => exact not_congr (ih e)
  | conj p q ih jh => exact and_congr (ih e) (jh e)
  | bex t p ih =>
    rw [truth,truth,← B.mapTerm f]
    constructor
    · rintro ⟨y,hy,ht⟩
      obtain ⟨x,rfl⟩ := B.onto y
      rw [← B.pushEq] at ht
      exact ⟨x,(B.lt _ _).mp hy,(ih _).mp ht⟩
    · rintro ⟨x,hx,ht⟩
      exact ⟨B.embed x,(B.lt _ _).mpr hx, by rw [← B.pushEq]; exact (ih _).mpr ht⟩

theorem pullBlock (f : B.Maps)
    (inj : ∀ {x y}, B.embed x = B.embed y → x = y)
    (p : Bounded.B) (k : Nat) (e : Nat → N) (h : block I p k (B.embed ∘ e)) :
    block A p k e := by
  induction k generalizing e with
  | zero => exact (B.mapTruth f inj e p).mp h
  | succ k ih =>
    obtain ⟨y,hy⟩ := h
    obtain ⟨x,rfl⟩ := B.onto y
    exact ⟨x,ih (push x e) (by rw [B.pushEq]; exact hy)⟩

theorem num (a : Nat) : B.embed (numeral A a) = numeral I a := by
  induction a with
  | zero => exact B.z
  | succ a ih => rw [numeral,numeral,B.s,ih]

theorem params (as : List Nat) :
    B.embed ∘ env A.zero (as.map (numeral A)) = env I.zero (as.map (numeral I)) := by
  induction as with
  | nil => exact funext (fun _ => B.z)
  | cons a as ih =>
    simp only [List.map_cons, env, B.pushEq, B.num, ih]

/-- The unused input is specialized to the interpreted zero.
No zero is inserted in the parameter or witness list. -/
theorem returnBlock {E : Short.Tests C J}
    (laws : Laws A run v) (many : ∀ k, ∃ r, run k r)
    (H : Rec I) (q : B.Comparisons E)
    (size : R → Nat) (bound : ∀ x, Stable run (fun r => v r x < size r))
    (p : Bounded.B) (k : Nat) (as : List Nat)
    (h : ∀ _ : M, block I p k (env I.zero (as.map (numeral I)))) (n : Nat) :
    ∃ j, n ≤ j ∧ ∃ r, run j r ∧ Hit p k as (size r) := by
  have f := B.maps (arithmetic laws many) H q
  refine readback laws many size bound p k as ?_ n
  apply B.pullBlock f (B.injective laws many)
  rw [B.params]
  exact h I.zero

#check returnBlock
#print axioms arithmetic
#print axioms mapTruth
#print axioms returnBlock
end Bottom
end LTF.F.Omega
