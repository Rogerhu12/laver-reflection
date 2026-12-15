import LTF.TOP3.Reading
import LTF.B.Sound
import LTF.G.UnitCells

/-! T3-R. Decode the numerical history into an internal list of
representatives, separately from the set-coded critical graph. -/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env atUn)
open LTF.G.UnitPA.Coded (sat_read)
variable {M : Type} [Ops M] [IsPA M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} (R : Reading a ρ r)

def Cell (h i : M) (x : α) : Prop := ∃ d, Gets h i d ∧ R.link d x

theorem cellUnique {h i : M} {x y : α} (l : R.Cell h i x) (u : R.Cell h i y) : x = y := by
  obtain ⟨d,hd,hx⟩ := l
  obtain ⟨e,he,hy⟩ := u
  have eq := gets_unique hd he
  rw [← eq] at hy
  exact (R.same hx hy).mp ((R.same hx hx).mpr rfl)

structure History (h m : M) (K : α) : Prop where
  last : R.Cell h m K
  first : ∃ z, R.Cell h (num 0) z ∧ ∀ u, ¬ r u z
  next : ∀ i, lt i m → ∃ x y, R.Cell h i x ∧ R.Cell h (S i) y ∧ B.IsSucc r x y

theorem total {h m : M} {K : α} (p : R.History h m K) {i : M} (hi : le i m) :
    ∃ x, R.Cell h i x ∧ ∀ y, R.Cell h i y → y = x := by
  have existsCell : ∃ x, R.Cell h i x := by
    rcases hi with hlt|rfl
    · obtain ⟨x,_,hx,_⟩ := p.next i hlt
      exact ⟨x,hx⟩
    · exact ⟨K,p.last⟩
  obtain ⟨x,hx⟩ := existsCell
  exact ⟨x,hx,fun _ hy => R.cellUnique hy hx⟩

private theorem nameAt (σ : Fin 14 → M) {K : α} (base : env 6 σ = ρ)
    (k : R.link (σ 5) K) (name : sat σ (Top.name a)) :
    ∃ h, Gets h (σ 6) (σ 5) ∧ R.History h (σ 6) K := by
  rw [Top.name,sat_ex] at name
  obtain ⟨h,name⟩ := name
  rw [sat_and,sat_and,sat_read] at name
  obtain ⟨last,first,chain⟩ := name
  refine ⟨h,last,⟨σ 5,last,k⟩,?_,?_⟩
  · rw [Top.first,sat_ex] at first
    obtain ⟨d,first⟩ := first
    rw [sat_and,sat_and,sat_read,atUn 8] at first
    let τ := ext d (ext h σ)
    have old : env 8 τ = ρ := base
    obtain ⟨z,hz⟩ := (R.typed d).mp (show sat (ext d ρ) a.upper from
      by rw [← old]; exact first.2.1)
    have p := (R.interpret (j := 8) (B.emptyAt 0) τ (fun _ => 0) (fun _ => z)
      old (fun _ => hz)).mp first.2.2
    exact ⟨z,⟨d,first.1,hz⟩,(B.holds_emptyAt ..).mp p⟩
  · intro i hi
    rw [Top.chain,sat] at chain
    have part := chain i
    rw [sat] at part
    have step := part hi
    rw [sat_ex] at step
    obtain ⟨d,p⟩ := step
    obtain ⟨e,p⟩ := (sat_ex ..).mp p
    let τ := ext e (ext d (ext i (ext h σ)))
    have old : env 10 τ = ρ := base
    rw [sat_and,sat_and,sat_and,sat_and,sat_read,sat_read,atUn 10,atUn 10] at p
    obtain ⟨xd,ye,td,te,suc⟩ := p
    obtain ⟨x,hx⟩ := (R.typed d).mp (show sat (ext d ρ) a.upper from
      by rw [← old]; exact td)
    obtain ⟨y,hy⟩ := (R.typed e).mp (show sat (ext e ρ) a.upper from
      by rw [← old]; exact te)
    let θ := fun j : Nat => if j = 0 then x else y
    have labels (j : Nat) : R.link (τ (if j = 0 then 1 else 0)) (θ j) := by
      by_cases eq : j = 0
      · simp only [θ,if_pos eq]
        exact hx
      · simp only [θ,if_neg eq]
        exact hy
    have t := (R.interpret (j := 10) (B.succAt 0 1) τ
      (fun j => if j = 0 then 1 else 0) θ old labels).mp suc
    rw [B.holds_succAt] at t
    exact ⟨x,y,⟨d,xd,hx⟩,⟨e,ye,hy⟩,t⟩

theorem ofName (σ : Fin 14 → M) {K : α} (base : env 6 σ = ρ)
    (k : R.link (σ 5) K) (name : sat σ (Top.name a)) :
    ∃ h, R.History h (σ 6) K := by
  obtain ⟨h,_,p⟩ := R.nameAt σ base k name
  exact ⟨h,p⟩

/-- The endpoint uses the very code in slot 5. The reading may assign other
codes to the same object, so we retain the arithmetic lookup explicitly. -/
theorem name_iff (σ : Fin 14 → M) {K : α} (base : env 6 σ = ρ)
    (k : R.link (σ 5) K) :
    sat σ (Top.name a) ↔ ∃ h, Gets h (σ 6) (σ 5) ∧ R.History h (σ 6) K := by
  refine ⟨R.nameAt σ base k,?_⟩
  rintro ⟨h,last,p⟩
  rw [Top.name,sat_ex]
  refine ⟨h,?_⟩
  rw [sat_and,sat_and,sat_read]
  refine ⟨last,?_,?_⟩
  · obtain ⟨z,⟨d,hd,hz⟩,empty⟩ := p.first
    let τ := ext d (ext h σ)
    have old : env 8 τ = ρ := base
    rw [Top.first,sat_ex]
    refine ⟨d,?_⟩
    rw [sat_and,sat_and,sat_read,atUn 8]
    refine ⟨hd,?_,?_⟩
    · change sat (ext d (env 8 τ)) a.upper
      rw [old]
      exact (R.typed d).mpr ⟨z,hz⟩
    · apply (R.interpret (j := 8) (B.emptyAt 0) τ (fun _ => 0) (fun _ => z)
        old (fun _ => hz)).mpr
      rw [B.holds_emptyAt]
      exact empty
  · rw [Top.chain,sat]
    intro i
    rw [sat]
    intro hi
    obtain ⟨x,y,⟨d,xd,hx⟩,⟨e,ye,hy⟩,step⟩ := p.next i hi
    let τ := ext e (ext d (ext i (ext h σ)))
    have old : env 10 τ = ρ := base
    let θ := fun j : Nat => if j = 0 then x else y
    have labels (j : Nat) : R.link (τ (if j = 0 then 1 else 0)) (θ j) := by
      by_cases eq : j = 0
      · simp only [θ,if_pos eq]
        exact hx
      · simp only [θ,if_neg eq]
        exact hy
    rw [sat_ex]
    refine ⟨d,(sat_ex ..).mpr ⟨e,?_⟩⟩
    rw [sat_and,sat_and,sat_and,sat_and,sat_read,sat_read,atUn 10,atUn 10]
    refine ⟨xd,ye,?_,?_,?_⟩
    · change sat (ext d (env 10 τ)) a.upper
      rw [old]
      exact (R.typed d).mpr ⟨x,hx⟩
    · change sat (ext e (env 10 τ)) a.upper
      rw [old]
      exact (R.typed e).mpr ⟨y,hy⟩
    · apply (R.interpret (j := 10) (B.succAt 0 1) τ
        (fun j => if j = 0 then 1 else 0) θ old labels).mpr
      rw [B.holds_succAt]
      exact step

#print axioms name_iff
#print axioms cellUnique
#print axioms total
#print axioms ofName
end LTF.TOP3.Reading
