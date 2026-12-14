import LTF.TOP3.GameBounds
import LTF.TOP3.GameStep

/-!
# The complete recursion test

Use the actual formula for recursion. A proposed graph that cannot
be refuted has a unique value at each position. PA induction through
the original argument forces all of its expected entries. The result
does not require an upper bound on the proposed last value.
-/
namespace LTF.TOP3.Signs.Game
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {b a k : M} {m : Nat} {F : M → M}
  {first : Binary} {next : Ternary}

private theorem endAt (d : Definable₂ (fun i j => j = F i))
    (s : le (num 5) b) (step : Advances b a k F next)
    (θ : Env M) (x y f : Fin m) (hx : θ x = beta a) (hy : θ y = beta k)
    (sf : Small (θ f)) (total : Total (θ f) (θ y))
    (zero : Entry rel (θ f) (beta (num 0)) (beta (F (num 0))))
    (good : ¬ Play b θ (steps next x y f).body false) :
    Entry rel (θ f) (beta k) (beta (F k)) := by
  rw [hy] at total
  refine induction_on k (expected d k (θ f)) (fun _ => zero) ?_ (le_refl _)
  intro i ih small
  have low := lt_of_lt_of_le (lt_succ_self i) small
  have old := ih (le_of_lt low)
  obtain ⟨w,new,_⟩ := total _ (within small)
  have eq : w = beta (F (S i)) := Classical.byContradiction fun bad =>
    good (falseSteps s step θ x y f hx hy sf i low w old new bad)
  exact eq ▸ new

def Clauses (first : Binary) (next : Ternary) (x y z f : Fin m) :=
  conj (pairsOnly f y) (conj (totalSingle f y)
    (conj (starts first x f) (conj (steps next x y f) (entry f y z))))

theorem yesGraph (s : le (num 5) b) (init : Initial b a F first)
    (step : Advances b a k F next) (θ : Env M) (x y z f : Fin m)
    (hx : θ x = beta a) (hy : θ y = beta k) (hz : θ z = beta (F k))
    (c : Chart F k (θ f)) : Play b θ (Clauses first next x y z f).body true := by
  simp only [Clauses,yesBoth]
  refine ⟨typedYes s θ f y ?_,(totalTest s θ f y c.small hy).1 ?_,
    (initialTest s init θ x f hx c.small).1 (c.hits _ (zero_le k)),
    trueSteps s step θ x y f hx hy c,(entryTest s θ f y z c.small).1 ?_⟩
  · rw [hy]
    exact c.typed
  · rw [hy]
    exact c.total
  · rw [hy,hz]
    exact c.hits _ (le_refl _)

theorem noGraph (d : Definable₂ (fun i j => j = F i))
    (s : le (num 5) b) (init : Initial b a F first)
    (step : Advances b a k F next) (θ : Env M) (x y z f : Fin m)
    (hx : θ x = beta a) (hy : θ y = beta k) (hz : θ z ≠ beta (F k)) :
    Play b θ (Clauses first next x y z f).body false := by
  simp only [Clauses,noBoth]
  by_cases sf : Small (θ f)
  · right
    by_cases total : Total (θ f) (θ y)
    · right
      by_cases zero : Entry rel (θ f) (beta (num 0)) (beta (F (num 0)))
      · right
        by_cases good : Play b θ (steps next x y f).body false
        · exact .inl good
        right
        apply (entryTest s θ f y z sf).2
        have last := endAt d s step θ x y f hx hy sf total zero good
        intro given
        rw [hy] at given total
        obtain ⟨u,_,uniq⟩ := total _ (.inr rfl)
        exact hz ((uniq _ given).trans (uniq _ last).symm)
      · exact .inl ((initialTest s init θ x f hx sf).2 zero)
    · exact .inl ((totalTest s θ f y sf hy).2 total)
  · exact .inl (badPairs s θ f y sf)

theorem recursionTest {n : M} (d : Definable₂ (fun i j => j = F i))
    (res : Reserve n b) (hk : le k n) (low : ∀ i, le i k → le (F i) n)
    (init : Initial b a F first) (step : Advances b a k F next)
    (θ : Env M) (x y z : Fin m) (hx : θ x = beta a) (hy : θ y = beta k) :
    Decides b θ (recursion first next x y z).body (θ z = beta (F k)) := by
  let body := Clauses first next (u x) (u y) (u z) (fresh m)
  change Decides b θ (conj (natural x) (conj (natural y) (existsF body))).body _
  simp only [Decides,yesBoth,noBoth,yesEx,noEx]
  constructor
  · intro hz
    obtain ⟨f,c⟩ := chartExists k d
    refine ⟨(decidesNatural _ res.1 θ x).1 ⟨_,hx⟩,(decidesNatural _ res.1 θ y).1 ⟨_,hy⟩,
      f,.inl (res.2 F k f hk low c),?_⟩
    apply yesGraph res.1 init step (setAt θ m f) (u x) (u y) (u z) (fresh m)
    · rwa [read_old]
    · rwa [read_old]
    · rwa [read_old]
    · rwa [read_new]
  · intro hz
    right
    right
    intro f
    apply noGraph d res.1 init step (setAt θ m f) (u x) (u y) (u z) (fresh m)
    · rwa [read_old]
    · rwa [read_old]
    · rwa [read_old]

#print axioms yesGraph
#print axioms noGraph
#print axioms recursionTest
end LTF.TOP3.Signs.Game
