import LTF.TOP3.GameGraph

/-!
# Initial and successor clauses

A successor can be checked at an arbitrary proposed output. When
challenging a false recursion choose the index under the given bound
and both values under the given graph. Only the input to the nested
operation needs to be correct.
-/
namespace LTF.TOP3.Signs.Game
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {b a k : M} {m : Nat} {F : M → M}
  {first : Binary} {next : Ternary}

def Initial (b a : M) (F : M → M) (first : Binary) :=
  ∀ {j} (θ : Env M) (x z : Fin j), θ x = beta a →
    Decides b θ (first x z).body (θ z = beta (F (num 0)))

def Advances (b a k : M) (F : M → M) (next : Ternary) :=
  ∀ i, lt i k → ∀ {j} (θ : Env M) (x y z : Fin j), θ x = beta a → θ y = beta (F i) →
    Decides b θ (next x y z).body (θ z = beta (F (S i)))

theorem initialTest (s : le (num 5) b) (init : Initial b a F first)
    (θ : Env M) (x f : Fin m) (hx : θ x = beta a) (sf : Small (θ f)) :
    Decides b θ (starts first x f).body (Entry rel (θ f) (beta (num 0)) (beta (F (num 0)))) := by
  let body := conj (B.ArithGraph.numeral 0 (u (fresh m)))
    (conj (entry (u₂ f) (u (fresh m)) (fresh (m+1))) (first (u₂ x) (fresh (m+1))))
  have decision (i v : Base M) :
      Decides b (setAt (setAt θ m i) (m+1) v) body.body
        (i = beta (num 0) ∧ Entry rel (θ f) i v ∧ v = beta (F (num 0))) := by
    let e := setAt (setAt θ m i) (m+1) v
    have o := decidesEmpty b s e (u (fresh m))
    have g := entryTest s e (u₂ f) (u (fresh m)) (fresh (m+1))
      (by simpa only [e,u₂,read_old] using sf)
    have h := init e (u₂ x) (fresh (m+1)) (by simpa only [e,u₂,read_old] using hx)
    have y := o.both (g.both h)
    simp only [e,u₂,read_old,read_new] at y
    exact y
  change Decides b θ (existsF (existsF body)).body _
  rw [Decides,yesEx,noEx]
  constructor
  · intro h
    refine ⟨_,zeroOk s,?_⟩
    rw [yesEx]
    refine ⟨beta (F (num 0)),?_,(decision _ _).1 ⟨rfl,h,rfl⟩⟩
    apply lower (i := (u f).val)
    rw [read_old]
    exact sf.output h
  · intro no i
    rw [noEx]
    intro v
    apply (decision i v).2
    rintro ⟨rfl,h,rfl⟩
    exact no h

theorem trueSteps (s : le (num 5) b) (step : Advances b a k F next)
    (θ : Env M) (x y f : Fin m) (hx : θ x = beta a) (hy : θ y = beta k)
    (g : Chart F k (θ f)) : Play b θ (steps next x y f).body true := by
  simp only [steps,yesAll,yesIf,noMem,read_old,read_new]
  intro i
  by_cases e : rel i (θ y)
  · right
    rw [hy] at e
    obtain ⟨j,hj,rfl⟩ := below e
    intro t
    let σ := setAt (setAt θ m (beta j)) (m+1) t
    have test := decidesSucc b σ (u (fresh m)) (fresh (m+1)) (k := j)
      (by simp only [σ,read_old,read_new])
    simp only [σ,read_new] at test
    by_cases eq : t = beta (S j)
    · subst t
      right
      intro v
      let τ := setAt (setAt (setAt θ m (beta j)) (m+1) (beta (S j))) (m+2) v
      have old := entryTest s τ (u₃ f) (u₂ (fresh m)) (fresh (m+2))
        (by simpa only [τ,u₃,u₂,read_old] using g.small)
      simp only [τ,u₃,u₂,read_old,read_new] at old
      by_cases hit : Entry rel (θ f) (beta j) v
      · right
        intro w
        let η := setAt τ (m+3) w
        have new := entryTest s η (u₄ f) (u₂ (fresh (m+1))) (fresh (m+3))
          (by simpa only [η,τ,u₄,u₃,u₂,read_old] using g.small)
        simp only [η,τ,u₄,u₃,u₂,read_old,read_new] at new
        by_cases last : Entry rel (θ f) (beta (S j)) w
        · have answer := step j hj η (u₄ x) (u (fresh (m+2))) (fresh (m+3))
            (by simpa only [η,τ,u₄,u₃,u₂,read_old] using hx)
            (by simpa only [η,τ,read_old,read_new] using g.read hit)
          simp only [η,τ,read_new] at answer
          exact .inr (answer.1 (g.read last))
        · exact .inl (new.2 last)
      · exact .inl (old.2 hit)
    · exact .inl (test.2 eq)
  · exact .inl e

theorem falseSteps (s : le (num 5) b) (step : Advances b a k F next)
    (θ : Env M) (x y f : Fin m) (hx : θ x = beta a) (hy : θ y = beta k)
    (sf : Small (θ f)) (i : M) (hi : lt i k) (w : Base M)
    (old : Entry rel (θ f) (beta i) (beta (F i))) (new : Entry rel (θ f) (beta (S i)) w)
    (bad : w ≠ beta (F (S i))) : Play b θ (steps next x y f).body false := by
  simp only [steps,noAll,noIf,yesMem,read_old,read_new]
  have e : rel (beta i) (θ y) := by rw [hy]; exact betaMem.mpr hi
  let σ := setAt (setAt θ m (beta i)) (m+1) (beta (S i))
  let τ := setAt σ (m+2) (beta (F i))
  let η := setAt τ (m+3) w
  have test := decidesSucc b σ (u (fresh m)) (fresh (m+1)) (k := i)
    (by simp only [σ,read_old,read_new])
  have u₀ := entryTest s τ (u₃ f) (u₂ (fresh m)) (fresh (m+2))
    (by simpa only [τ,σ,u₃,u₂,read_old] using sf)
  have u₁ := entryTest s η (u₄ f) (u₂ (fresh (m+1))) (fresh (m+3))
    (by simpa only [η,τ,σ,u₄,u₃,u₂,read_old] using sf)
  have no := step i hi η (u₄ x) (u (fresh (m+2))) (fresh (m+3))
    (by simpa only [η,τ,σ,u₄,u₃,u₂,read_old] using hx)
    (by simp only [η,τ,read_old,read_new])
  simp only [η,τ,σ,u₄,u₃,u₂,read_old,read_new] at test u₀ u₁ no
  refine ⟨beta i,?_,e,beta (S i),?_,test.1 trivial,beta (F i),?_,u₀.1 old,w,?_,u₁.1 new,no.2 bad⟩
  · apply lower (i := y.val)
    rw [hy] at e ⊢
    exact finiteMem e
  · refine .inr ⟨(fresh m).val,?_⟩
    rw [read_new,betaStep]
    exact le_refl _
  · apply lower (i := (u₂ f).val)
    rw [show u₂ f = u (u f) from rfl,read_old,read_old]
    exact sf.output old
  · apply lower (i := (u₃ f).val)
    simp only [u₃,u₂,read_old]
    exact sf.output new

#print axioms initialTest
#print axioms trueSteps
#print axioms falseSteps
end LTF.TOP3.Signs.Game
