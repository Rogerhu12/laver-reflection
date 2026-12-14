import LTF.TOP3.GameDomain
import LTF.H6.ReadBound

/-!
# Paired entries in the bottom game

A false doubleton test has a distinguishing member in the allowed
range. For a real pair both of its inner sets have smaller labels.
No bound on the value being tested is needed.
-/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {b c : M} {θ : Env M} {m : Nat}

namespace Game

theorem yesEx (p : Scoped (m+1)) :
    Play b θ (existsF p).body true ↔
      ∃ x, Allowed b θ x ∧ Play b (setAt θ m x) p.body true := Iff.rfl

theorem noEx (p : Scoped (m+1)) :
    Play b θ (existsF p).body false ↔
      ∀ x, Play b (setAt θ m x) p.body false := Iff.rfl

theorem yesAll (p : Scoped (m+1)) :
    Play b θ (univ p).body true ↔
      ∀ x, Play b (setAt θ m x) p.body true := Iff.rfl

theorem noAll (p : Scoped (m+1)) :
    Play b θ (univ p).body false ↔
      ∃ x, Allowed b θ x ∧ Play b (setAt θ m x) p.body false := Iff.rfl

theorem yesBoth (p q : Scoped m) :
    Play b θ (conj p q).body true ↔ Play b θ p.body true ∧ Play b θ q.body true := Iff.rfl

theorem noBoth (p q : Scoped m) :
    Play b θ (conj p q).body false ↔ Play b θ p.body false ∨ Play b θ q.body false := Iff.rfl

theorem yesIf (p q : Scoped m) :
    Play b θ (arr p q).body true ↔ Play b θ p.body false ∨ Play b θ q.body true := Iff.rfl

theorem noIf (p q : Scoped m) :
    Play b θ (arr p q).body false ↔ Play b θ p.body true ∧ Play b θ q.body false := Iff.rfl

theorem yesMem (i j : Fin m) :
    Play b θ (mem i j).body true ↔ rel (θ i) (θ j) := Iff.rfl

theorem noMem (i j : Fin m) :
    Play b θ (mem i j).body false ↔ ¬ rel (θ i) (θ j) := Iff.rfl

theorem yesEq (i j : Fin m) :
    Play b θ (eq i j).body true ↔ θ i = θ j := Iff.rfl

theorem noEq (i j : Fin m) :
    Play b θ (eq i j).body false ↔ θ i ≠ θ j := Iff.rfl

theorem lower {i : Nat} {x : Base M} (h : lt x.val (θ i).val) : Allowed b θ x :=
  Allowed.ofSlot (l := i) (le_of_lt h)

theorem zeroOk (s : le (num 5) b) : Allowed b θ (beta (num 0)) := by
  apply Or.inl
  rw [betaVal,mul_zero]
  exact le_trans (show le (S (num 0)) (num 5 : M) from
    by rw [LTF.A.Model.numeral 4]; exact succ_le_of_lt (zero_lt_succ _)) s

private theorem counter (s : le (num 5) b) (x y : Base M) :
    ∃ i, Allowed b θ (beta i) ∧ ¬ (beta i = x ∨ beta i = y) := by
  let z : M := num 0
  have d (i j : M) (h : lt i j) : beta i ≠ beta j :=
    fun e => lt_irrefl _ (betaMem.mp (e ▸ betaMem.mpr h : rel (beta j) (beta j)))
  have a := d z (S z) (lt_succ_self _)
  have g := d (S z) (S (S z)) (lt_succ_self _)
  have t := d z (S (S z)) (lt_trans (lt_succ_self _) (lt_succ_self _))
  have h : le (beta (S (S z))).val b := by
    rw [betaStep,betaStep,betaVal,mul_zero]
    rw [LTF.A.Model.numeral 4,LTF.A.Model.numeral 3,LTF.A.Model.numeral 2,LTF.A.Model.numeral 1,LTF.A.Model.numeral 0] at s
    exact s
  have p : Allowed b θ (beta z) := zeroOk s
  have q : Allowed b θ (beta (S z)) := .inl (le_of_lt
    (lt_of_lt_of_le (betaInc (lt_succ_self _)) h))
  have r : Allowed b θ (beta (S (S z))) := .inl h
  by_cases e : beta z = x ∨ beta z = y
  · by_cases f : beta (S z) = x ∨ beta (S z) = y
    · exact ⟨_,r,by grind⟩
    · exact ⟨_,q,f⟩
  · exact ⟨_,p,e⟩

theorem double (s : le (num 5) b) (θ : Env M) (w x y : Fin m) :
    Decides b θ (doubleton w x y).body (Doubleton rel (θ w) (θ x) (θ y)) := by
  unfold doubleton
  apply universal (P := fun z => rel z (θ w) ↔ z = θ x ∨ z = θ y)
  · intro z
    let e := setAt θ m z
    have row := (decidesMem b e (fresh m) (u w)).iff
      ((decidesEq b e (fresh m) (u x)).either (decidesEq b e (fresh m) (u y)))
    simp only [e,read_new,read_old] at row
    exact row
  · refine checkRow (Signs.slot b θ w) ?_ (counter s (θ x) (θ y))
    rintro _ (rfl|rfl) <;> exact Signs.slot b θ _

theorem pairTest (s : le (num 5) b) (θ : Env M) (w x y : Fin m) :
    Decides b θ (orderedPair w x y).body (Pair rel (θ w) (θ x) (θ y)) := by
  let body := conj (doubleton (u (fresh m)) (u₂ x) (u₂ x))
    (conj (doubleton (fresh (m+1)) (u₂ x) (u₂ y))
      (doubleton (u₂ w) (u (fresh m)) (fresh (m+1))))
  have test (p q : Base M) :
      Decides b (setAt (setAt θ m p) (m+1) q) body.body
        (Doubleton rel p (θ x) (θ x) ∧ Doubleton rel q (θ x) (θ y) ∧
          Doubleton rel (θ w) p q) := by
    let e := setAt (setAt θ m p) (m+1) q
    have hits := (double s e (u (fresh m)) (u₂ x) (u₂ x)).both
      ((double s e (fresh (m+1)) (u₂ x) (u₂ y)).both
        (double s e (u₂ w) (u (fresh m)) (fresh (m+1))))
    simp only [e,u₂,read_new,read_old] at hits
    exact hits
  change Decides b θ (existsF (existsF body)).body _
  rw [Decides,yesEx,noEx]
  constructor
  · rintro ⟨p,q,hp,hq,hw⟩
    have a (v : Base M) (h : rel v (θ w)) : lt v.val (θ w).val :=
      FiniteGraph.finite_lt (FiniteGraph.finite_double hw) h
    refine ⟨p,lower (i := w.val) (a _ ((hw _).mpr (.inl rfl))),?_⟩
    rw [yesEx]
    refine ⟨q,?_,(test p q).1 ⟨hp,hq,hw⟩⟩
    apply lower (i := (u w).val)
    rw [read_old]
    exact a _ ((hw _).mpr (.inr rfl))
  · intro no p
    rw [noEx]
    exact fun q => (test p q).2 (fun h => no ⟨p,q,h⟩)

def Small (f : Base M) := ∀ z, rel z f → lt z.val f.val

theorem entryTest (s : le (num 5) b) (θ : Env M) (f i a : Fin m) (sf : Small (θ f)) :
    Decides b θ (entry f i a).body (Entry rel (θ f) (θ i) (θ a)) := by
  let body := conj (mem (fresh m) (u f)) (orderedPair (fresh m) (u i) (u a))
  have test (p : Base M) : Decides b (setAt θ m p) body.body
      (rel p (θ f) ∧ Pair rel p (θ i) (θ a)) := by
    let e := setAt θ m p
    have t := (decidesMem b e (fresh m) (u f)).both (pairTest s e (fresh m) (u i) (u a))
    simp only [e,read_old,read_new] at t
    exact t
  change Decides b θ (existsF body).body _
  rw [Decides,yesEx,noEx]
  exact ⟨fun ⟨p,h,q⟩ => ⟨p,lower (i := f.val) (sf p h),(test p).1 ⟨h,q⟩⟩,
    fun no p => (test p).2 (fun h => no ⟨p,h⟩)⟩

theorem Small.output {f x y : Base M} (sf : Small f)
    (entry : Entry rel f x y) : lt y.val f.val := by
  obtain ⟨p,h,q⟩ := entry
  exact lt_trans (FiniteGraph.pair_lt q).2 (sf p h)

#print axioms double
#print axioms pairTest
#print axioms entryTest
end Game
end LTF.TOP3.Signs
