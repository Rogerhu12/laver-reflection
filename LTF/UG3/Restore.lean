import LTF.UG3.Many

/-! Restore the original bound names of a relativized test in the
    Hilbert calculus. Shadowing of earlier binders is permitted. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinates (replace)
open Relativize (rel)

variable {Γ : List Formula} {p q : Formula} {v z i j x y : Nat} {vals dst : Nat → Nat}

theorem agreeAt (p : Formula) (v z : Nat) (a : ∀ j, p.occurs j = true → vals j = dst j) :
    realize v z vals p = realize v z dst p := by
  induction p generalizing z vals dst with
  | eq i j | mem i j =>
    simp [realize,a i (by simp [occurs]),a j (by simp [occurs])]
  | neg p hp =>
    have e := hp (vals := vals) (dst := dst) z a
    simp [realize,e]
  | imp p q hp hq =>
    have l := hp (vals := vals) (dst := dst) z (fun j h => a j (by simp [occurs,h]))
    have r := hq (vals := vals) (dst := dst) z (fun j h => a j (by simp [occurs,h]))
    simp [realize,l,r]
  | all i p hp =>
    have e : ∀ j, p.occurs j = true → replace vals i z j = replace dst i z j := by
      intro j hj
      by_cases n : i = j
      · simp [replace,n]
      · simp [replace,n,a j (by simp [occurs,Ne.symm n,hj])]
    simp [realize,hp (z+1) e]

def unbound (v : Nat) : Formula → Prop
  | eq _ _ | mem _ _ => True
  | neg p => unbound v p
  | imp p q => unbound v p ∧ unbound v q
  | all i p => i ≠ v ∧ unbound v p

theorem initially (d : p.bound ≤ v) : unbound v p := by
  induction p with
  | eq | mem => trivial
  | neg _ hp => exact hp d
  | imp _ _ hp hq =>
    simp only [bound] at d
    exact ⟨hp (by omega), hq (by omega)⟩
  | all _ _ hp =>
    simp only [bound] at d
    exact ⟨by omega,hp (by omega)⟩

theorem stillFree (a : unbound v p) (x y : Nat) : unbound v (p.change x y) := by
  induction p with
  | eq | mem => trivial
  | neg _ hp => exact hp a
  | imp _ _ hp hq =>
    simp only [unbound] at a
    exact ⟨hp a.1,hq a.2⟩
  | all i p hp =>
    by_cases e : i = x
    · simpa [change,e] using a
    · simp only [unbound] at a
      simp only [change,if_neg e,unbound]
      exact ⟨a.1,hp a.2⟩

private def localRelabel (h : p.bound ≤ z) (lo : i < z) (v0 : v < z) (i0 : i ≠ v) :
    Seq [] (iff (realize v z id (all i p))
      (all i (imp (mem i v) (realize v (z+1) id p)))) := by
  let f := fun j : Nat => if j = i ∨ j = z then v else j
  have a : ∀ j, f j ≠ z := by
    intro j
    unfold f
    split <;> omega
  have b : ∀ j, f j ≠ i := by
    intro j
    unfold f
    split <;> omega
  have u : realize v z id (all i p) = all z (byName v z f i p z) := by
    have e := agreeAt p v (z+1) (vals := replace id i z) (dst := replace f i z) (by
      intro j hj
      have t := occursBelow h hj
      by_cases l : i = j
      · simp [replace,l]
      · simp [replace,l,f,Ne.symm l,(Nat.ne_of_lt t)])
    simp [realize,byName,e]
  have w : all i (imp (mem i v) (realize v (z+1) id p)) = all i (byName v z f i p i) := by
    have e := agreeAt p v (z+1) (vals := id) (dst := replace f i i) (by
      intro j hj
      have t := occursBelow h hj
      by_cases l : i = j
      · simp [replace,l]
      · simp [replace,l,f,Ne.symm l,(Nat.ne_of_lt t)])
    simp [byName,e]
  rw [u,w]
  exact Seq.pair (renameOne Seq.top (Nat.ne_of_lt v0) i0.symm (Nat.ne_of_lt lo) a b (fun j e _ => by omega)).intro
    (renameOne Seq.top i0.symm (Nat.ne_of_lt v0) (Nat.ne_of_lt lo).symm b a (fun j e _ => by omega)).intro

def restore {z : Nat} (p : Formula) (h : p.bound ≤ z) (v0 : v < z) (u : unbound v p) :
    Seq [] (iff (realize v z id p) (rel v p)) := by
  cases p with
  | eq | mem => exact Relativize.same _
  | neg p => exact Relativize.reverse (restore p h v0 u)
  | imp p q =>
    simp only [bound] at h
    simp only [unbound] at u
    have a := restore (z := z) p (by omega) v0 u.1
    have b := restore (z := z) q (by omega) v0 u.2
    exact Relativize.arrow a b.weak
  | all i p =>
    simp only [bound] at h
    simp only [unbound] at u
    have b := restore (z := z+1) p (by omega) (by omega) u.2
    have a := localRelabel (p := p) (i := i) (by omega) (by omega) v0 u.1
    exact link a (Relativize.localTest b.weak (by simp [Fresh]))
termination_by structural p

theorem changedBound (d : p.bound ≤ y) (x : Nat) : (p.change x y).bound ≤ y+1 := by
  induction p with
  | eq i j | mem i j =>
    simp only [bound] at d
    simp only [change,bound]
    split <;> split <;> omega
  | neg _ hp => exact hp d
  | imp _ _ hp hq =>
    simp only [bound] at d
    simp only [change,bound]
    have l := hp (by omega)
    have r := hq (by omega)
    omega
  | all i _ hp =>
    simp only [bound] at d
    simp only [change,bound]
    have l := hp (by omega)
    split <;> omega

theorem realizesChange (p : Formula) (v z : Nat) (x y : Nat) (h : p.bound ≤ y)
    (vals dst : Nat → Nat) (d : ∀ j, vals (substAt x y j) = dst j) :
    realize v z vals (p.change x y) = realize v z dst p := by
  induction p generalizing z vals dst with
  | eq i j | mem i j =>
    have a := d i
    have b := d j
    unfold substAt at a b
    simp [realize,change,a,b]
  | neg p hp =>
    simp [realize,change,hp z h vals dst d]
  | imp p q hp hq =>
    simp only [bound] at h
    have l := hp z (by omega) vals dst d
    have r := hq z (by omega) vals dst d
    simp [realize,change,l,r]
  | all i p hp =>
    simp only [bound] at h
    by_cases e : i = x
    · have b := agreeAt p v (z+1) (vals := replace vals i z) (dst := replace dst i z) (by
        intro j _
        by_cases n : i = j
        · simp [replace,n]
        · have m : j ≠ x := by omega
          simpa [replace,n,substAt,m] using d j)
      simp only [change,if_pos e,realize,b]
    · have a : ∀ j, replace vals i z (substAt x y j) = replace dst i z j := by
        intro j
        have u : i ≠ y := by omega
        by_cases n : i = j
        · subst j
          simp [replace,substAt,e]
        · by_cases k : j = x
          · simpa [replace,n,substAt,k,u,e] using d j
          · simpa [replace,n,substAt,k] using d j
      have b := hp (z+1) (by omega) _ _ a
      simp [realize,change,e,b]

end LTF.UG3.Arity
