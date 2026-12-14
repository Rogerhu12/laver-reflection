import LTF.TOP3.GameRename

/-! T3-R. Signed games for the empty and successor tests with the
actual renaming algorithm, including a freshly chosen universal slot. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B (Fm emptyAt succAt)
open LTF.B.Fm (setAt binder)
open LTF.B.ZFHelpers (iffF orF)
variable {M : Type} [Ops M] [IsPA M] {θ : Env M} {b k : M} {i j t : Nat}

theorem betaNum (n : Nat) : (beta (num n : M)).val = num (2*n+1) := by
  rw [betaVal,S,num_add,num_mul]

theorem payZero (small : le (num 5) b) : le (beta (num 0)).val b := by
  rw [betaNum]
  exact le_trans (le_of_lt (num_lt.mpr (by decide))) small

private theorem emptyAux (b : M) (small : le (num 5) b) (θ : Env M) (i t : Nat)
    (ne : i ≠ t) :
    Decides b θ (.all t (.neg (.mem t i))) (θ i = beta (num 0)) := by
  have h (x : Base M) : Decides b (setAt θ t x) (.neg (.mem t i)) (¬ rel x (θ i)) := by
    apply (decidesMem b (setAt θ t x) t i).neg.change
    simp [setAt,ne]
  have enough (ok : ∀ z, Allowed b θ z → ¬ rel z (θ i)) : ∀ z, ¬ rel z (θ i) := by
    rcases bottom (θ i) with s|g
    · exact fun z r => ok z ((slot b θ i).member (s z r)) r
    · exact (ok _ (.inl (payZero small)) (g _)).elim
  apply (universal h enough).change
  exact ⟨fun u => objExt (fun z => iff_of_false (u z) (Omega.zero _ z)),
    fun e => by rw [e]; exact Omega.zero _⟩

private theorem emptyName (b : M) (small : le (num 5) b) (θ : Env M) (ρ : Nat → Nat)
    (i t : Nat) (ne : i ≠ t) :
    Decides b θ ((Fm.all t (.neg (.mem t i))).rename ρ) (θ (ρ i) = beta (num 0)) := by
  let p := Fm.neg (.mem t i)
  have fresh : ρ i ≠ binder ρ t p :=
    Fm.binder_fresh ρ (by simp [p,Fm.free]) ne
  simp only [Fm.rename,setAt,ne,if_false,↓reduceIte]
  exact emptyAux b small θ (ρ i) _ fresh

theorem renamedEmpty (b : M) (small : le (num 5) b) (θ : Env M) (ρ : Nat → Nat)
    (i : Nat) : Decides b θ ((emptyAt i).rename ρ) (θ (ρ i) = beta (num 0)) := by
  unfold emptyAt
  apply emptyName b small θ ρ i
  split <;> omega

theorem decidesEmpty (b : M) (small : le (num 5) b) (θ : Env M) (i : Nat) :
    Decides b θ (emptyAt i) (θ i = beta (num 0)) := by
  simpa only [Fm.rename_id,id_eq] using renamedEmpty b small θ id i

private def shape (i j t : Nat) :=
  iffF (.mem t j) (orF (.mem t i) (.eq t i))

private theorem succAux (b : M) (θ : Env M) (i j t : Nat)
    (ne : i ≠ t) (nj : j ≠ t) (h : θ i = beta k) :
    Decides b θ (.all t (shape i j t)) (θ j = beta (S k)) := by
  let P := fun x => rel x (θ j) ↔ rel x (θ i) ∨ x = θ i
  have step (x : Base M) : Decides b (setAt θ t x) (shape i j t) (P x) := by
    let v := setAt θ t x
    apply ((decidesMem b v t j).iff ((decidesMem b v t i).either (decidesEq b v t i))).change
    simp [P,v,setAt,ne,nj]
  have enough (r : ∀ z, Allowed b θ z → P z) : ∀ z, P z := checkSucc h (slot b θ j) r
  apply (universal step enough).change
  unfold P
  rw [h]
  constructor
  · exact fun u => objExt fun z => (u z).trans ((Omega.step (num 0) k z).symm)
  · intro e
    rw [e]
    exact Omega.step (num 0) k

private theorem succName (b : M) (θ : Env M) (ρ : Nat → Nat)
    (i j t : Nat) (ne : i ≠ t) (nj : j ≠ t) (h : θ (ρ i) = beta k) :
    Decides b θ ((Fm.all t (shape i j t)).rename ρ) (θ (ρ j) = beta (S k)) := by
  let z := binder ρ t (shape i j t)
  have fi : ρ i ≠ z :=
    Fm.binder_fresh ρ (by simp [shape,iffF,B.ZFHelpers.andF,orF,Fm.free]) ne
  have fj : ρ j ≠ z :=
    Fm.binder_fresh ρ (by simp [shape,iffF,B.ZFHelpers.andF,orF,Fm.free]) nj
  have eq : (Fm.all t (shape i j t)).rename ρ = Fm.all z (shape (ρ i) (ρ j) z) := by
    rw [Fm.rename]
    change Fm.all z ((shape i j t).rename (setAt ρ t z)) = _
    simp [shape,iffF,B.ZFHelpers.andF,orF,Fm.rename,setAt,ne,nj]
  rw [eq]
  exact succAux b θ (ρ i) (ρ j) z fi fj h

theorem renamedSucc (b : M) (θ : Env M) (ρ : Nat → Nat) (i j : Nat)
    (h : θ (ρ i) = beta k) :
    Decides b θ ((succAt i j).rename ρ) (θ (ρ j) = beta (S k)) := by
  let t := if i = 7 ∨ j = 7 then i+j+8 else 7
  exact succName b θ ρ i j t (by unfold t; split <;> omega)
    (by unfold t; split <;> omega) h

theorem decidesSucc (b : M) (θ : Env M) (i j : Nat) {k : M} (h : θ i = beta k) :
    Decides b θ (succAt i j) (θ j = beta (S k)) := by
  simpa only [Fm.rename_id,id_eq] using renamedSucc b θ id i j h

#print axioms decidesEmpty
#print axioms decidesSucc
end LTF.TOP3.Signs
