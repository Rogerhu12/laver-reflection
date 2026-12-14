import LTF.UG2.Alphabet
import LTF.UG2.Assignment
import LTF.UG2.ChangeName

/-! Instantiate assignment changes at internal names and external value
slots. The syntactic side conditions only prevent capture. Inequalities
between the internal names themselves remain object-language premises. -/
namespace LTF.UG2.AdaptKeys
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open EntryCanon (query)
open Alphabet (key names)
open Assignment (maps)
set_option maxRecDepth 16384

private theorem high (i : Nat) : 300 ≤ key i := by
  unfold key
  omega

private theorem low {i : Nat} (h : i ∈ names) : key i < 500 := by
  simp [names] at h
  unfold key
  omega

private theorem moveQuery {a : Nat} (ha : 200 ≤ a) {b s k x : Nat} :
    (query s k x).change a b =
      query (if s = a then b else s) (if k = a then b else k) (if x = a then b else x) := by
  have h16 : 16 ≠ a := by omega
  have h17 : 17 ≠ a := by omega
  have h18 : 18 ≠ a := by omega
  have h19 : 19 ≠ a := by omega
  simp [query, Restriction.unordered, ex, iff, conj, change, h16, h17, h18, h19]

private theorem allowQuery {b : Nat} (hb : 200 ≤ b) {a s k x : Nat} :
    (query s k x).allowed a b = true := by
  have b16 : (16 != b) = true := by simp <;> omega
  have b17 : (17 != b) = true := by simp <;> omega
  have b18 : (18 != b) = true := by simp <;> omega
  have b19 : (19 != b) = true := by simp <;> omega
  simp [query, Restriction.unordered, ex, iff, conj, allowed, b16, b17, b18, b19] <;> omega

private theorem quietQuery {a s k x : Nat} (ha : 200 ≤ a)
    (hs : s ≠ a) (hk : k ≠ a) (hx : x ≠ a) :
    (query s k x).occurs a = false := by
  simp [query, Restriction.unordered, ex, iff, conj, occurs] <;> omega

private theorem fixed {s v a : Nat} (hs : s = 210 ∨ s = 211)
    (hv : v = 3 ∨ v = 4) (ha : a = 244 ∨ a = 245) {b : Nat} :
    (maps s v).change a b = maps s v := by
  apply ChangeName.inert
  rcases hs with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases ha with rfl | rfl <;> decide

private def step (s t v k x : Nat) :=
  imp (conj (maps s v) (conj (mem k 6) (mem x v)))
    (ex t (conj (maps t v) (conj (Assignment.off k s t) (query t k x))))

private def prepare (s t v : Nat) (hs : (s = 210 ∧ t = 211) ∨ (s = 211 ∧ t = 210))
    (hv : v = 3 ∨ v = 4) : Tree (all 244 (all 245 (step s t v 244 245))) := by
  have a := Tree.generalize 211 (Tree.generalize 212 Assignment.update)
  have b : Seq [] (step 210 213 50 244 245) :=
    ((Seq.mp.liftTree a).inst 244 (by decide +kernel)).inst 245 (by decide +kernel)
  have c := Tree.generalize 210 (Tree.generalize 50 b.proof)
  by_cases e : s = 210
  · have f : t = 211 := by omega
    subst s t
    by_cases d : v = 3
    · subst v
      have m : Seq [] (step 210 213 3 244 245) :=
        ((Seq.mp.liftTree c).inst 210 (by decide +kernel)).inst 3 (by decide +kernel)
      have n : Seq [] (step 210 211 3 244 245) := Alpha.convert m (by decide +kernel)
      exact Tree.generalize 244 (Tree.generalize 245 n.proof)
    · have j : v = 4 := by omega
      subst v
      have m : Seq [] (step 210 213 4 244 245) :=
        ((Seq.mp.liftTree c).inst 210 (by decide +kernel)).inst 4 (by decide +kernel)
      have n : Seq [] (step 210 211 4 244 245) := Alpha.convert m (by decide +kernel)
      exact Tree.generalize 244 (Tree.generalize 245 n.proof)
  · have f : t = 210 := by omega
    have g : s = 211 := by omega
    subst s t
    by_cases d : v = 3
    · subst v
      have m : Seq [] (step 211 213 3 244 245) :=
        ((Seq.mp.liftTree c).inst 211 (by decide +kernel)).inst 3 (by decide +kernel)
      have n : Seq [] (step 211 210 3 244 245) := Alpha.convert m (by decide +kernel)
      exact Tree.generalize 244 (Tree.generalize 245 n.proof)
    · have j : v = 4 := by omega
      subst v
      have m : Seq [] (step 211 213 4 244 245) :=
        ((Seq.mp.liftTree c).inst 211 (by decide +kernel)).inst 4 (by decide +kernel)
      have n : Seq [] (step 211 210 4 244 245) := Alpha.convert m (by decide +kernel)
      exact Tree.generalize 244 (Tree.generalize 245 n.proof)

private theorem replaceStep {s t v i x : Nat}
    (hs : (s = 210 ∧ t = 211) ∨ (s = 211 ∧ t = 210)) (hv : v = 3 ∨ v = 4) :
    ((step s t v 244 245).change 244 (key i)).change 245 x = step s t v (key i) x := by
  have hi := high i
  have s4 : s ≠ 244 := by omega
  have s5 : s ≠ 245 := by omega
  have t4 : t ≠ 244 := by omega
  have t5 : t ≠ 245 := by omega
  have v4 : v ≠ 244 := by omega
  have v5 : v ≠ 245 := by omega
  have i5 : key i ≠ 245 := by omega
  have s' : s = 210 ∨ s = 211 := by omega
  have t' : t = 210 ∨ t = 211 := by omega
  have a4 : 200 ≤ 244 := by decide +kernel
  have a5 : 200 ≤ 245 := by decide +kernel
  simp [step, Assignment.off, ex, conj, change, moveQuery a4, moveQuery a5,
    s4, s5, t4, t5, v4, v5, i5, fixed s' hv (a:=244) (by decide +kernel),
    fixed s' hv (a:=245) (by decide +kernel), fixed t' hv (a:=244) (by decide +kernel),
    fixed t' hv (a:=245) (by decide +kernel)]

def update (s t v x i : Nat) :
    ((s = 210 ∧ t = 211) ∨ (s = 211 ∧ t = 210)) → (v = 3 ∨ v = 4) →
    i ∈ names → 500 ≤ x →
    Tree (imp (conj (maps s v) (conj (mem (key i) 6) (mem x v)))
      (ex t (conj (maps t v) (conj (Assignment.off (key i) s t) (query t (key i) x))))) := by
  intro hs hv _ hx
  have a : Seq [] (all 244 (all 245 (step s t v 244 245))) := ⟨prepare s t v hs hv⟩
  have m : (step s t v 244 245).bound ≤ 300 := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hv with rfl | rfl <;> decide
  have n : (all 245 (step s t v 244 245)).bound ≤ key i := by
    have h := high i
    change max (245+1) (step s t v 244 245).bound ≤ key i
    omega
  have b : Seq [] (all 245 ((step s t v 244 245).change 244 (key i))) :=
    a.inst (key i) (ChangeName.high n)
  have d := b.inst x (ChangeName.highAfter (by omega))
  rw [replaceStep hs hv] at d
  exact d.proof

private def point (t v k x : Nat) := conj (mem x v) (query t k x)
private def rangeAt (t v k : Nat) := imp (mem k 6) (ex 245 (point t v k 245))

private def readAt (t v : Nat) (ht : t = 210 ∨ t = 211) (hv : v = 3 ∨ v = 4) :
    Tree (imp (maps t v) (all 244 (rangeAt t v 244))) := by
  have a : Seq [] (imp (maps 210 50) (all 244 (rangeAt 210 50 244))) :=
    Alpha.convert (Seq.mp.liftTree Assignment.value) (by decide +kernel)
  have b := Tree.generalize 210 (Tree.generalize 50 a.proof)
  by_cases e : t = 210
  · subst t
    by_cases d : v = 3
    · subst v
      have m : Seq [] (imp (maps 210 3) (all 244 (rangeAt 210 3 244))) :=
        ((Seq.mp.liftTree b).inst 210 (by decide +kernel)).inst 3 (by decide +kernel)
      exact m.proof
    · have j : v = 4 := by omega
      subst v
      have m : Seq [] (imp (maps 210 4) (all 244 (rangeAt 210 4 244))) :=
        ((Seq.mp.liftTree b).inst 210 (by decide +kernel)).inst 4 (by decide +kernel)
      exact m.proof
  · have f : t = 211 := by omega
    subst t
    by_cases d : v = 3
    · subst v
      have m : Seq [] (imp (maps 211 3) (all 244 (rangeAt 211 3 244))) :=
        ((Seq.mp.liftTree b).inst 211 (by decide +kernel)).inst 3 (by decide +kernel)
      exact m.proof
    · have j : v = 4 := by omega
      subst v
      have m : Seq [] (imp (maps 211 4) (all 244 (rangeAt 211 4 244))) :=
        ((Seq.mp.liftTree b).inst 211 (by decide +kernel)).inst 4 (by decide +kernel)
      exact m.proof

def value (t v x i : Nat) : (t = 210 ∨ t = 211) → (v = 3 ∨ v = 4) →
    i ∈ names → 500 ≤ x →
    Tree (imp (maps t v) (imp (mem (key i) 6)
      (ex x (conj (mem x v) (query t (key i) x))))) := by
  intro ht hv hi hx
  have h := high i
  have l := low hi
  have a : Seq [maps t v] (all 244 (rangeAt t v 244)) :=
    (Seq.mp.liftTree (readAt t v ht hv)).mp Seq.top
  have u : (rangeAt t v 244).bound ≤ 300 := by
    rcases ht with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have m : Seq [maps t v] (rangeAt t v (key i)) := by
    have t4 : t ≠ 244 := by omega
    have v4 : v ≠ 244 := by omega
    simpa [rangeAt, point, conj, ex, change, t4, v4, moveQuery (a:=244) (by decide +kernel)]
      using a.inst (key i) (ChangeName.high (by omega))
  let Γ := [mem (key i) 6,maps t v]
  have d : Seq Γ (ex x (point t v (key i) x)) := by
    have r : Fresh 245 Γ := by
      have n : (maps t v).occurs 245 = false := by
        rcases ht with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
      simp [Fresh, Γ, n, occurs] <;> omega
    have f : (ex x (point t v (key i) x)).occurs 245 = false := by
      have q : (query t (key i) x).occurs 245 = false :=
        quietQuery (by decide +kernel) (by omega) (by omega) (by omega)
      simp [point, conj, ex, occurs, q] <;> omega
    apply Seq.obtainEx (m.weak.mp Seq.top) _ r f
    let Δ := point t v (key i) 245 :: Γ
    have z : Seq Δ (point t v (key i) 245) := Seq.top
    let p := all x (neg (point t v (key i) x))
    have y : Seq (p::Δ) (all x (neg (point t v (key i) x))) := Seq.top
    have w : Seq (p::Δ) (neg (point t v (key i) 245)) := by
      have tx : t ≠ x := by omega
      have ix : key i ≠ x := by omega
      have vx : v ≠ x := by omega
      have o : (neg (point t v (key i) x)).allowed x 245 = true := by
        simp [point, conj, allowed, allowQuery (b:=245) (by decide +kernel)]
      simpa [point, conj, change, tx, ix, vx, moveQuery (a:=x) (by omega)]
        using y.inst 245 o
    exact Seq.deny z.weak w
  exact d.intro.intro.proof

def off (s t x i j : Nat) : ((s = 210 ∧ t = 211) ∨ (s = 211 ∧ t = 210)) →
    i ∈ names → j ∈ names → 500 ≤ x →
    Tree (imp (Assignment.off (key i) s t) (imp (conj (neg (eq (key j) (key i)))
      (query s (key j) x)) (query t (key j) x))) := by
  intro hs _ _ hx
  have hi := high i
  have hj := high j
  let Γ := [Assignment.off (key i) s t]
  have h : Seq Γ (Assignment.off (key i) s t) := Seq.top
  have m : Seq Γ (all 201 (imp (conj (neg (eq (key j) (key i)))
      (query s (key j) 201)) (query t (key j) 201))) := by
    have i0 : key i ≠ 200 := by omega
    have s0 : s ≠ 200 := by omega
    have t0 : t ≠ 200 := by omega
    have j0 : 201 ≠ key j := by omega
    simpa [conj, change, i0, s0, t0, moveQuery (a:=200) (by decide +kernel)] using
      h.inst (key j) (by
        simp [conj, allowed, allowQuery (b:=key j) (by omega), j0] <;> omega)
  have r : Seq Γ (imp (conj (neg (eq (key j) (key i))) (query s (key j) x))
      (query t (key j) x)) := by
    have i1 : key i ≠ 201 := by omega
    have j1 : key j ≠ 201 := by omega
    have s1 : s ≠ 201 := by omega
    have t1 : t ≠ 201 := by omega
    simpa [conj, change, i1, j1, s1, t1, moveQuery (a:=201) (by decide +kernel)] using
      m.inst x (by simp [conj, allowed, allowQuery (b:=x) (by omega)])
  exact r.intro.proof

end LTF.UG2.AdaptKeys
