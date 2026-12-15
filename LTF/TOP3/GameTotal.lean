import LTF.TOP3.GamePair
import LTF.TOP3.GameNatural

/-!
# Domain and totality checks in the arithmetic game

An infinite candidate graph contains the empty set, which cannot be
a pair. On any remaining candidate every component of every entry can
be chosen using the label of the graph itself.
-/
namespace LTF.TOP3.Signs.Game
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {b k : M} {θ : Env M} {m : Nat}
  {f y : Base M}

def Typed (f y : Base M) :=
  ∀ p, rel p f → ∃ i a, AtMost rel i y ∧ (∃ j, a = beta j) ∧ Pair rel p i a

def Total (f y : Base M) :=
  ∀ i, AtMost rel i y → ∃ a, Entry rel f i a ∧ ∀ z, Entry rel f i z → z = a

theorem atMostTest (b : M) (θ : Env M) (i y : Fin m) :
    Decides b θ (atMost i y).body (AtMost rel (θ i) (θ y)) :=
  (decidesMem b θ i y).either (decidesEq b θ i y)

theorem typedYes (s : le (num 5) b) (θ : Env M) (f y : Fin m)
    (typed : Typed (θ f) (θ y)) : Play b θ (pairsOnly f y).body true := by
  simp only [pairsOnly,yesAll,yesIf,noMem,yesEx,yesBoth,read_new,read_old]
  intro p
  by_cases hp : rel p (θ f)
  · obtain ⟨i,a,low,nat,pair⟩ := typed p hp
    obtain ⟨ip,ap⟩ := FiniteGraph.pair_lt pair
    right
    refine ⟨i,?_,a,?_,?_⟩
    · apply lower (i := (fresh m).val)
      rwa [read_new]
    · apply lower (i := (u (fresh m)).val)
      rwa [read_old,read_new]
    let e := setAt (setAt (setAt θ m p) (m+1) i) (m+2) a
    have d := atMostTest b e (u (fresh (m+1))) (u₃ y)
    have n := decidesNatural b s e (fresh (m+2))
    have o := pairTest s e (u₂ (fresh m)) (u (fresh (m+1))) (fresh (m+2))
    simp only [e,u₃,u₂,read_new,read_old] at d n o
    exact ⟨d.1 low,n.1 nat,o.1 pair⟩
  · exact .inl hp

theorem badPairs (s : le (num 5) b) (θ : Env M) (f y : Fin m)
    (h : ¬ Small (θ f)) : Play b θ (pairsOnly f y).body false := by
  have all := (bottom (θ f)).resolve_left h
  simp only [pairsOnly,noAll,noIf,yesMem,noEx,noBoth,read_new,read_old]
  refine ⟨beta (num 0),zeroOk s,all _,?_⟩
  intro i a
  right
  right
  let e := setAt (setAt (setAt θ m (beta (num 0))) (m+1) i) (m+2) a
  have o := pairTest s e (u₂ (fresh m)) (u (fresh (m+1))) (fresh (m+2))
  simp only [e,u₂,read_new,read_old] at o
  apply o.2
  rintro ⟨v,w,_,_,q⟩
  exact Omega.zero _ v ((q v).mpr (.inl rfl))

private theorem singleTest (s : le (num 5) b) (θ : Env M) (f i a : Fin m)
    (sf : Small (θ f)) :
    Decides b θ (univ (arr (entry (u f) (u i) (fresh m))
      (eq (fresh m) (u a)))).body
      (∀ z, Entry rel (θ f) (θ i) z → z = θ a) := by
  apply universal (P := fun z => Entry rel (θ f) (θ i) z → z = θ a)
  · intro z
    let e := setAt θ m z
    have t := (entryTest s e (u f) (u i) (fresh m)
      (by simpa only [e,read_old] using sf)).imp (decidesEq b e (fresh m) (u a))
    simp only [e,read_old,read_new] at t
    exact t
  · exact fun h z read => h z (lower (i := f.val) (sf.output read)) read

private theorem someTest (s : le (num 5) b) (θ : Env M) (f i : Fin m)
    (sf : Small (θ f)) :
    Decides b θ (existsF (conj (entry (u f) (u i) (fresh m))
      (univ (arr (entry (u₂ f) (u₂ i) (fresh (m+1)))
        (eq (fresh (m+1)) (u (fresh m))))))).body
      (∃ a, Entry rel (θ f) (θ i) a ∧ ∀ z, Entry rel (θ f) (θ i) z → z = a) := by
  let body := conj (entry (u f) (u i) (fresh m))
    (univ (arr (entry (u₂ f) (u₂ i) (fresh (m+1)))
      (eq (fresh (m+1)) (u (fresh m)))))
  have test (a : Base M) : Decides b (setAt θ m a) body.body
      (Entry rel (θ f) (θ i) a ∧ ∀ z, Entry rel (θ f) (θ i) z → z = a) := by
    let e := setAt θ m a
    have l : Small (e (u f)) := by simpa only [e,read_old] using sf
    have t := (entryTest s e (u f) (u i) (fresh m) l).both
      (singleTest s e (u f) (u i) (fresh m) l)
    simp only [e,read_old,read_new] at t
    exact t
  rw [Decides,yesEx,noEx]
  exact ⟨fun ⟨a,h,g⟩ => ⟨a,lower (i := f.val) (sf.output h),(test a).1 ⟨h,g⟩⟩,
    fun no a => (test a).2 (fun h => no ⟨a,h⟩)⟩

theorem totalTest (s : le (num 5) b) (θ : Env M) (f y : Fin m)
    (sf : Small (θ f)) (hy : θ y = beta k) :
    Decides b θ (totalSingle f y).body (Total (θ f) (θ y)) := by
  unfold totalSingle
  apply universal (P := fun i => AtMost rel i (θ y) →
    ∃ a, Entry rel (θ f) i a ∧ ∀ z, Entry rel (θ f) i z → z = a)
  · intro i
    let e := setAt θ m i
    have t := (atMostTest b e (fresh m) (u y)).imp
      (someTest s e (u f) (fresh m) (by simpa only [e,read_old] using sf))
    simp only [e,read_old,read_new] at t
    exact t
  · intro h i hi
    apply h i _ hi
    rcases hi with e|rfl
    · apply lower (i := y.val)
      rw [hy] at e ⊢
      exact finiteMem e
    · exact Signs.slot b θ _

#print axioms typedYes
#print axioms badPairs
#print axioms totalTest
end LTF.TOP3.Signs.Game
