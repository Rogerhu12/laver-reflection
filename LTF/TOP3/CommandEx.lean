import LTF.TOP3.CommandForms

/-! Costs for universal introduction and existential witnesses.
An installed value persists through the two steps turning a positive
body into the rejection of a universal negation. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {d a b n x : M} {w u v : W}

theorem Frame.parts {i j : Nat} (e : F.Step (num (i+j)) w v) :
    ∃ z, F.Step (num i) w z ∧ F.Step (num j) z v := by
  rw [num_add] at e
  exact F.split e

theorem validAt {c : M} (make : ∀ {w v}, F.Step n w v → (s c).pos v) :
    Valid (Test.top F) s n c :=
  fun e r => (s c).reject.clash (make e) ((s c).neg.stable e r.2)

theorem validLater {n k : Nat} {c : M} (a : Valid (Test.top F) s (num n) c)
    (l : n ≤ k) : Valid (Test.top F) s (num k) c := by
  rcases Nat.lt_or_eq_of_le l with small|rfl
  · exact Closes.weaken a (le_of_lt (num_lt.mpr small))
  exact a

theorem iffLow (h : lt (iffC a b) d) : lt a d ∧ lt b d :=
  ⟨argL (argL (insideNeg h)),argR (argL (insideNeg h))⟩

theorem exLow (h : lt (existsC x a) d) : lt x d ∧ lt a d :=
  ⟨varLow (insideNeg h),insideNeg (subLow (insideNeg h))⟩

theorem conjLow (h : lt (conj a b) d) : lt a d ∧ lt b d :=
  ⟨argL (insideNeg h),insideNeg (argR (insideNeg h))⟩

theorem disjLow (h : lt (disj a b) d) : lt a d ∧ lt b d :=
  ⟨insideNeg (argL h),argR h⟩

namespace Logic
variable (f : Logic d (Test.top F) s R)
include f

theorem validAll {k : Nat} (hc : lt (quant x a) d) (g : Valid (Test.top F) s (num k) a) :
    Valid (Test.top F) s (num (k+1)) (quant x a) := by
  obtain ⟨_,q⟩ := f.all hc
  rw [numeral k]
  exact (q.binder (f.change (varLow hc))).generalize g

theorem allYes {k : Nat} {D : Test F} (hc : lt (quant x a) d)
    (e : F.Step (num (k+1)) w v) (p : D w)
    (body : ∀ {w u v}, F.Step (num k) u v → D w → R x w u → (s a).pos v) :
    (s (quant x a)).pos v := by
  obtain ⟨K,g⟩ := f.all hc
  rw [numeral k] at e
  apply g.rejects.abstracted (P := D) _ e p
  intro w z step pair
  obtain ⟨u,hit,_,no⟩ := (g.read trivial).mp pair.2
  obtain ⟨v,move,_⟩ := (f.change (varLow hc)).lift step trivial hit
  exact (s a).reject.clash (body move pair.1 hit) ((s a).neg.stable move no)

theorem allClash (hc : lt (quant x a) d) (hit : R x w u)
    (yes : (s (quant x a)).pos w) (no : (s a).neg u) : False := by
  obtain ⟨K,g⟩ := f.all hc
  exact g.rejects.clash ((g.read trivial).mpr ⟨u,hit,trivial,no⟩) yes

theorem exYes (hc : lt (existsC x a) d) (e : F.Step (num 2) w v)
    (hit : R x w u) (yes : (s a).pos u) : (s (existsC x a)).pos v := by
  obtain ⟨y,k,j⟩ := Frame.parts (i := 1) (j := 1) e
  obtain ⟨z,r,l⟩ := (f.change (exLow hc).1).lift k trivial hit
  obtain ⟨K,g⟩ := f.all (insideNeg hc)
  have no := f.double (subLow (insideNeg hc)) r yes
  have bad : K y := (g.read trivial).mpr ⟨z,l,trivial,no⟩
  unfold existsC
  rw [f.flip hc]
  exact (s _).reject.now (P := K) g.rejects.clash j bad

theorem exLater {k : Nat} (hc : lt (existsC x a) d)
    (e : F.Step (num (k+2)) w v) (hit : R x w u)
    (yes : ∀ {z}, F.Step (num k) u z → (s a).pos z) :
    (s (existsC x a)).pos v := by
  obtain ⟨y,j,l⟩ := Frame.parts (i := k) (j := 2) e
  obtain ⟨z,r,m⟩ := (f.change (exLow hc).1).lift j trivial hit
  exact f.exYes hc l m (yes r)

end Logic
#print axioms Logic.allYes
#print axioms Logic.exLater
end LTF.TOP3.Command
