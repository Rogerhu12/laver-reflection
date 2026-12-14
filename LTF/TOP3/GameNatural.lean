import LTF.TOP3.GameOmega
import LTF.H6.NaturalRead

/-! T3-R. Both signs of the actual capture-avoiding naturalness
template, including its uses at the bound slots of recursive
arithmetic graphs. The reserved label pays for omega. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B (Fm)
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {b k e : M}

theorem decidesNatural (b : M) (small : le (num 5) b) {m : Nat} (θ : Env M) (i : Fin m) :
    Decides b θ (B.ArithGraph.natural i).body (∃ k, θ i = beta k) := by
  let ρ := setAt id 0 i.val
  let η := θ ∘ ρ
  have sync : Same η (B.X.natFm 0) ρ θ := fun _ _ => rfl
  have eq : θ i = η 0 := rfl
  rw [eq]
  exact ⟨fun h => (naturalGame small η).1 h ρ θ sync,
    fun h => (naturalGame small η).2 h ρ θ sync⟩

private theorem oneAux (b : M) (small : le (num 5) b) (θ : Env M)
    (i j : Nat) (ne : i ≠ j) :
    Decides b θ (B.pack j (B.emptyAt j) (B.succAt j i)) (θ i = beta (num 1)) := by
  change ((θ i = beta (num 1) → ∃ z, Allowed b θ z ∧
    Play b (setAt θ j z) (B.emptyAt j) true ∧
    Play b (setAt θ j z) (B.succAt j i) true) ∧
    (θ i ≠ beta (num 1) → ∀ z, Play b (setAt θ j z) (B.emptyAt j) false ∨
    Play b (setAt θ j z) (B.succAt j i) false))
  constructor
  · intro h
    let v := setAt θ j (beta (num 0))
    have a : v j = beta (num 0) := by simp [v,setAt]
    have f : v i = beta (S (num 0)) := by simp only [v,setAt,ne,↓reduceIte,← numeral 0,h]
    refine ⟨beta (num 0),.inl (payZero small),?_⟩
    exact ⟨(decidesEmpty b small v j).1 a,(decidesSucc b v j i a).1 f⟩
  · intro no z
    let v := setAt θ j z
    by_cases hz : v j = beta (num 0)
    · right
      apply (decidesSucc b v j i hz).2
      simpa only [v,setAt,ne,↓reduceIte,← numeral 0] using no
    · exact .inl ((decidesEmpty b small v j).2 hz)

theorem decidesOne (b : M) (small : le (num 5) b) (θ : Env M) (i : Nat) :
    Decides b θ (B.nm 1 i) (θ i = beta (num 1)) :=
  oneAux b small θ i (1-i) (by omega)

theorem naturalSigns (r : Room e
    (num (B.ArithGraph.natural (m := 1) 0).body.code) b)
    (small : le (num 5) b) (x : M) (read : Diagonal.Lookup e (num 0) x) :
    ((∃ k, x = History.beta k) → Pos (num (B.ArithGraph.natural (m := 1) 0).body.code) e) ∧
    (¬ (∃ k, x = History.beta k) → Neg (num (B.ArithGraph.natural (m := 1) 0).body.code) e) := by
  obtain ⟨θ,m⟩ := Binders.assignmentAt r.1
  have bound := decidesNatural b small θ (m := 1) 0
  have eq : (∃ k, x = History.beta k) ↔ ∃ k, θ 0 = beta k := by
    rw [Diagonal.unique read (m 0)]
    apply exists_congr
    intro k
    change (θ 0).val = (beta k).val ↔ θ 0 = beta k
    exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : Base M => z.val) h⟩
  have d := Play.toSigns (p := (B.ArithGraph.natural (m := 1) 0).body) m r
  exact ⟨fun h => d.1 (bound.1 (eq.mp h)),fun h => d.2 (bound.2 (fun q => h (eq.mpr q)))⟩

#print axioms decidesOne
#print axioms decidesNatural
#print axioms naturalSigns
end LTF.TOP3.Signs
