import LTF.TOP3.GameDomain

/-! T3-R. Rename a bounded strategy without assuming that an
assignment update commutes with raw slot replacement. Only names at
free variables may pay for a chosen counterexample in this argument. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B (Fm)
open LTF.B.Fm (setAt binder)
variable {M : Type} [Ops M] [IsPA M] {θ η : Env M} {b : M}
  {p q : Fm} {d : Bool} {i j : Nat} {ρ : Nat → Nat} {x : Base M}

def Same (θ : Env M) (p : Fm) (ρ : Nat → Nat) (η : Env M) :=
  ∀ j, p.free j = true → η (ρ j) = θ j

def Paid (b : M) (θ : Env M) (p : Fm) (x : Base M) :=
  le x.val b ∨ ∃ j, p.free j = true ∧ le x.val (S (S (θ j).val))

def Game (b : M) (θ : Env M) (p : Fm) (d : Bool) :=
  ∀ ρ η, Same θ p ρ η → Play b η (p.rename ρ) d

theorem Same.left (s : Same θ (.imp p q) ρ η) : Same θ p ρ η :=
  fun j h => s j (by simp [Fm.free,h])

theorem Same.right (s : Same θ (.imp p q) ρ η) : Same θ q ρ η :=
  fun j h => s j (by simp [Fm.free,h])

theorem Same.update (s : Same θ (.all i p) ρ η) (x : Base M) :
    Same (setAt θ i x) p (setAt ρ i (binder ρ i p)) (setAt η (binder ρ i p) x) := by
  intro j hj
  by_cases h : j = i
  · subst j
    simp [setAt]
  · have a := s j (by simp [Fm.free,hj,h])
    simp [setAt,h,Fm.binder_fresh ρ hj h,a]

theorem Paid.allows (k : Paid b θ p x) (s : Same θ p ρ η) : Allowed b η x := by
  rcases k with h|⟨j,hf,h⟩
  · exact .inl h
  · exact .inr ⟨ρ j,by rw [s j hf]; exact h⟩

theorem Paid.slot (j : Nat) (f : p.free j = true) (g : le x.val (θ j).val) :
    Paid b θ p x :=
  .inr ⟨j,f,le_trans g (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))⟩

theorem Game.raw (g : Game b θ p d) : Play b θ p d := by
  simpa only [Fm.rename_id] using g id θ (fun _ _ => rfl)

theorem Game.atom (h : rel (θ i) (θ j)) : Game b θ (.mem i j) true := by
  intro f v sync
  rw [Fm.rename,Play,sync i (by simp [Fm.free]),sync j (by simp [Fm.free])]
  exact h

theorem Game.notAtom (h : ¬ rel (θ i) (θ j)) : Game b θ (.mem i j) false := by
  intro f v sync
  rw [Fm.rename,Play,sync i (by simp [Fm.free]),sync j (by simp [Fm.free])]
  exact h

theorem Game.left (l : Game b θ p false) : Game b θ (.imp p q) true := by
  intro f v sync
  rw [Fm.rename,Play]
  exact .inl (l _ _ sync.left)

theorem Game.right (r : Game b θ q true) : Game b θ (.imp p q) true := by
  intro f v sync
  rw [Fm.rename,Play]
  exact .inr (r _ _ sync.right)

theorem Game.deny (l : Game b θ p true) (r : Game b θ q false) :
    Game b θ (.imp p q) false := by
  intro f v sync
  rw [Fm.rename,Play]
  exact ⟨l _ _ sync.left,r _ _ sync.right⟩

theorem Game.all (h : ∀ x, Game b (setAt θ i x) p true) :
    Game b θ (.all i p) true := by
  intro f v sync
  rw [Fm.rename,Play]
  exact fun x => h x _ _ (sync.update x)

theorem Game.counter (k : Paid b θ (.all i p) x) (h : Game b (setAt θ i x) p false) :
    Game b θ (.all i p) false := by
  intro f v sync
  rw [Fm.rename,Play]
  exact ⟨x,k.allows sync,h _ _ (sync.update x)⟩

#print axioms Game.counter
end LTF.TOP3.Signs
