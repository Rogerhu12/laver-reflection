import LTF.TOPJOIN.Schedule

/-! A name read by an earlier decision is either below the price,
the default name, or its own fresh counterexample. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
open LTF.H6.Diagonal (Lookup existsLookup unique)

def Free (i x : M) := le i x ∧ lt (num 1) x ∧ ∀ j, lt j i → fresh j ≠ x

theorem freeTag {r : Nat} (t : 0 < r) (l : le i (pair (num r) a)) :
    Free i (pair (num r) a) := by
  refine ⟨l,?_,fun j _ => freshNe (Nat.ne_of_gt t) j a⟩
  rw [numeral 0]
  exact lt_of_le_of_lt (succ_le_of_lt (num_lt.mpr t)) (fst_lt_pair ..)

theorem AnySlot.free (g : AnySlot i x) : Free i x := by
  rcases g with ((⟨rfl,y,rfl|rfl⟩|rfl|rfl|rfl)| (rfl|rfl|rfl|rfl) |rfl)
  · exact freeTag (by decide) (le_refl _)
  · exact freeTag (by decide) (le_refl _)
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  · exact freeTag (by decide) (le_of_lt (snd_lt_pair ..))
  refine ⟨le_of_lt (freshAbove _),defaultBelow _,?_⟩
  intro j l e
  have z := freshIncreases l
  rw [e] at z
  exact lt_irrefl _ z

theorem Free.old (s : Free i x) (t : lt e i) (g : Lookup e j y) : y ≠ x := by
  intro h
  subst y
  rcases smallName g with m|m
  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans m t) s.1)
  have r := s.2.1
  rw [m] at r
  exact lt_irrefl _ r

theorem Free.changed (s : Free i x) (t : lt e i) (u : lt j i)
    (g : H6.Assignment.Change e a (fresh j) f) (h : Lookup f q y) : y ≠ x := by
  by_cases eq : q = a
  · subst q
    rw [unique h g.1]
    exact s.2.2 _ u
  obtain ⟨z,v⟩ := existsLookup e q
  rw [unique h (g.2 q eq z v)]
  exact s.old t v

theorem preserveAll {A : M → Sign (LTF.DESCENT.Trial.frame L p d)}
    (s : AnySlot i x) (hi : lt i k) (room : le (fresh k) d)
    (step : Pinned.alter (Env.edit p d) x w o) (t : kept A i w.point) :
    kept A i o.point := by
  refine ⟨trivial,?_⟩
  intro j h
  have old {q e} (e' : j = pair q e) : atEnv e w.point = atEnv e o.point := by
    subst j
    exact atOff (fitHere (lt_trans h hi) room)
      (fun _ _ _ u => s.free.old (lt_trans (snd_lt_pair ..) h) u) step.2
  rcases t.2 j h with pos | (⟨q,e,g,r,n⟩|⟨a,q,e,f,g,r,n⟩)
  · left
    intro q e eq
    rw [← old eq]
    exact pos _ _ eq
  · right
    left
    refine ⟨q,e,g,r,?_⟩
    rw [← old g]
    exact n
  right
  right
  refine ⟨a,q,e,f,g,r,?_⟩
  subst j
  have fit := (fitHere (lt_trans h hi) room).change
    (lt_of_lt_of_le (freshIncreases (lt_trans h hi)) room) r
  rw [← atOff fit (fun _ _ _ m => s.free.changed (lt_trans (snd_lt_pair ..) h) h r m) step.2]
  exact n

#print axioms preserveAll
end LTF.TOPJOIN
