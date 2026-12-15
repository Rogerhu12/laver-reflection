import LTF.B.FromTape.WitnessFunction

/-! A structural test for capture-free equality of named formulas.
The comparison forgets only bound names. Its proof constructs an
ordinary Hilbert tree by opening both binders at a common fresh name. -/
namespace LTF.B.FromTape.Body.Witness.Index
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula

def atBinder (i : Nat) (σ : Nat → Nat) (x : Nat) := if x = i then 0 else σ x + 1

def indices (σ : Nat → Nat) : Formula → Formula
  | .eq x y => eq (σ x) (σ y)
  | .mem x y => mem (σ x) (σ y)
  | .neg p => neg (indices σ p)
  | .imp p q => imp (indices σ p) (indices σ q)
  | .all i p => all 0 (indices (atBinder i σ) p)

private def uses (v : Nat) : Formula → Bool
  | .eq x y | .mem x y => (x == v) || (y == v)
  | .neg p => uses v p
  | .imp p q => uses v p || uses v q
  | .all _ p => uses (v+1) p

private theorem support (p : Formula) (σ : Nat → Nat) (v : Nat) :
    uses v (indices σ p) = true ↔ ∃ i, σ i = v ∧ p.occurs i = true := by
  induction p generalizing σ v with
  | eq x y | mem x y =>
    simp only [indices,uses,occurs,Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro (e|e)
      · exact ⟨x,e,.inl rfl⟩
      · exact ⟨y,e,.inr rfl⟩
    · rintro ⟨i,e,rfl|rfl⟩
      · exact .inl e
      · exact .inr e
  | neg p h => exact h σ v
  | imp p q a b =>
    simp only [indices,uses,occurs,Bool.or_eq_true,a,b]
    constructor
    · rintro (⟨i,e,u⟩|⟨i,e,u⟩)
      · exact ⟨i,e,.inl u⟩
      · exact ⟨i,e,.inr u⟩
    · rintro ⟨i,e,u|u⟩
      · exact .inl ⟨i,e,u⟩
      · exact .inr ⟨i,e,u⟩
  | all j p a =>
    simp only [indices,uses,a,occurs,Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ⟨i,e,u⟩
      by_cases h : i = j
      · simp [atBinder,h] at e
      · exact ⟨i,by simpa [atBinder,h] using e,h,u⟩
    · rintro ⟨i,e,h,u⟩
      exact ⟨i,by simp [atBinder,h,e],u⟩

private theorem missing {p q : Formula} {j : Nat}
    (d : indices id p = indices id (all j q)) : p.occurs j = false := by
  apply Bool.eq_false_iff.mpr
  intro use
  have h := (support p id j).mpr ⟨j,rfl,use⟩
  rw [d] at h
  obtain ⟨i,e,r⟩ := (support _ id j).mp h
  change i = j at e
  simp [occurs,e] at r

private def extName (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

private def relabel (f : Nat → Nat) : Formula → Formula
  | .eq x y => eq (f x) (f y)
  | .mem x y => mem (f x) (f y)
  | .neg p => neg (relabel f p)
  | .imp p q => imp (relabel f p) (relabel f q)
  | .all i p => all i (relabel (extName f) p)

private theorem compose (p : Formula) (f σ : Nat → Nat) :
    relabel f (indices σ p) = indices (f ∘ σ) p := by
  induction p generalizing f σ with
  | eq | mem => rfl
  | neg _ a => simp only [indices,relabel,a]
  | imp _ _ a b => simp only [indices,relabel,a,b]
  | all i p a =>
    have e : extName f ∘ atBinder i σ = atBinder i (f ∘ σ) := by
      funext j
      by_cases h : j = i <;> simp [Function.comp_apply,atBinder,extName,h]
    rw [indices,relabel,indices,a,e]

private def replace (i z : Nat) (σ : Nat → Nat) (x : Nat) :=
  if x = i then σ z else σ x

private theorem changeIndices (p : Formula) (i z : Nat) (σ : Nat → Nat) (h : p.bound ≤ z) :
    indices σ (p.change i z) = indices (replace i z σ) p := by
  induction p generalizing σ with
  | eq x y | mem x y =>
    by_cases u : x = i <;> by_cases v : y = i <;> simp [change,indices,replace,u,v]
  | neg p a => rw [change,indices,indices,a σ h]
  | imp p q a b =>
    rw [bound] at h
    rw [change,indices,indices,a σ (by omega),b σ (by omega)]
  | all j p a =>
    rw [bound] at h
    have ne : z ≠ j := by omega
    by_cases u : j = i
    · subst j
      have e : atBinder i (replace i z σ) = atBinder i σ := by
        funext x
        by_cases hx : x = i <;> simp [atBinder,replace,hx]
      rw [change,if_pos rfl,indices,indices,e]
    · have e : replace i z (atBinder j σ) = atBinder j (replace i z σ) := by
        funext x
        by_cases hx : x = i
        · simp [hx,replace,atBinder,Ne.symm u,ne]
        · simp [replace,atBinder,hx]
      rw [change,if_neg u,indices,indices,a _ (by omega),e]

private def drop (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => k

private theorem dropAt (z i : Nat) : drop z ∘ atBinder i id = replace i z id := by
  funext x
  by_cases h : x = i <;> simp [Function.comp_apply,atBinder,drop,replace,h]

theorem openSame {i j : Nat} {p q : Formula}
    (e : indices (atBinder i id) p = indices (atBinder j id) q)
    (z : Nat) (hp : p.bound ≤ z) (hq : q.bound ≤ z) :
    indices id (p.change i z) = indices id (q.change j z) := by
  have t := congrArg (relabel (drop z)) e
  rw [compose,compose,dropAt,dropAt] at t
  rw [changeIndices _ _ _ _ hp,changeIndices _ _ _ _ hq]
  exact t

theorem absent {i j : Nat} {p q : Formula}
    (e : indices (atBinder i id) p = indices (atBinder j id) q) :
    (all i p).occurs j = false :=
  missing (p := all i p) (q := q) (j := j) (congrArg (all 0) e)

end LTF.B.FromTape.Body.Witness.Index
