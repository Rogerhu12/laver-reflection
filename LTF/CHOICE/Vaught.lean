import LTF.CHOICE.Scope
import LTF.CHOICE.ImageFormula

namespace LTF.CHOICE
open G B.Fm
variable {X Y Γ : Type} [Scope Y Γ] {r : X → X → Prop} {s : Y → Y → Prop} {f : X → Y}
  {n : Nat} {L : Γ → (Nat → Y) → Prop} {P Q : Γ → Prop}

namespace ImageFormula

theorem Express.congr (p : Express s f n L P) (h : ∀ z, P z ↔ Q z) :
    Express s f n L Q :=
  (show P = Q from funext (fun z => propext (h z))) ▸ p

theorem Express.both (p : Express s f n L P) (q : Express s f n L Q) :
    Express s f n L (fun z => P z ∧ Q z) := by
  apply (p.imp q.neg).neg.congr
  intro z
  exact ⟨fun h => ⟨Classical.byContradiction (fun v => h (fun a => (v a).elim)),
    Classical.byContradiction (fun v => h (fun _ => v))⟩,fun h g => g h.1 h.2⟩

theorem express (x₀ : X) (d : TypedPure s f P) (h : Slots f n L) (b : Stable n L) :
    Express s f n L P := by
  induction d generalizing n with
  | eq u v => exact atomic x₀ h u v Eq .eq (fun _ _ _ => Iff.rfl)
  | mem u v => exact atomic x₀ h u v s .mem (fun _ _ _ => Iff.rfl)
  | neg _ ih => exact (ih h b).neg
  | both _ _ ih jh => exact (ih h b).both (jh h b)
  | imp _ _ ih jh => exact (ih h b).imp (jh h b)
  | either _ _ ih jh =>
    apply ((ih h b).neg.imp (jh h b)).congr
    exact fun z => ⟨fun t => (Classical.em _).imp id t,fun g m => g.resolve_left m⟩
  | iff' _ _ ih jh =>
    apply (((ih h b).imp (jh h b)).both ((jh h b).imp (ih h b))).congr
    exact fun _ => ⟨fun t => ⟨t.1,t.2⟩,fun g => ⟨g.mp,g.mpr⟩⟩
  | @all Δ _ A _ ih => exact Express.all (A := A) b (ih h.bind b.bind)
  | @ex Δ _ A _ ih =>
    apply (Express.all (A := fun z x => ¬ A z x) b (ih h.bind b.bind).neg).neg.congr
    exact fun _ => ⟨fun t => Classical.byContradiction (fun k => t (fun x o => k ⟨x,o⟩)),
      fun ⟨x,g⟩ k => k x g⟩

theorem image (x₀ : X) {P : Y → Prop} (d : TypedPure s f P) :
    ∃ (a : Nat → X) (p : B.Fm), ∀ y,
      Holds s (setAt (fun i => f (a i)) 0 y) p ↔ P y := by
  let L := fun (y : Y) (b : Nat → Y) => b 0 = y
  have slots : Slots f 1 L := by
    intro v h
    cases SlotVar.simple h with
    | param x => exact .inl ⟨x,fun _ => rfl⟩
    | root => exact .inr ⟨0,by decide,fun _ _ e => e⟩
  have stable : Stable 1 L := by
    intro y b h i hi z
    unfold L
    rw [setAt,if_neg (by omega : 0 ≠ i)]
    exact h
  obtain ⟨k,l,a,p,t⟩ := express x₀ d slots stable 1 (Nat.le_refl _)
  refine ⟨a,p,fun y => t y _ (by simp [L,setAt]) ?_⟩
  intro i hi _
  rw [setAt,if_neg (by omega : i ≠ 0)]

end ImageFormula

namespace Elementary
variable (E : Elementary r s f)

include E

theorem reflect (a : Nat → X) (p : B.Fm) (i : Nat)
    (h : ∃ y, Holds s (setAt (fun j => f (a j)) i y) p) :
    ∃ x, Holds s (setAt (fun j => f (a j)) i (f x)) p := by
  apply Classical.byContradiction
  intro no
  have a' : Holds r a (.all i (.neg p)) := by
    rw [Holds]
    intro x t
    have k := (E (setAt a i x) p).mp t
    have eq : (fun j => f (setAt a i x j)) = setAt (fun j => f (a j)) i (f x) := by
      funext j
      unfold setAt
      split <;> rfl
    exact no ⟨x,eq ▸ k⟩
  obtain ⟨y,u⟩ := h
  exact ((E a _).mp a') y u

theorem tv (x₀ : X) : UseTV s f := by
  intro P d h
  obtain ⟨a,p,t⟩ := ImageFormula.image x₀ d
  obtain ⟨y,k⟩ := h
  obtain ⟨x,l⟩ := E.reflect a p 0 ⟨y,(t y).mpr k⟩
  exact ⟨x,(t (f x)).mp l⟩

theorem eq (x y : X) : x = y ↔ f x = f y := by
  let a := fun i : Nat => if i = 0 then x else y
  exact E a (.eq 0 1)

theorem mem (x y : X) : r x y ↔ s (f x) (f y) := by
  let a := fun i : Nat => if i = 0 then x else y
  exact E a (.mem 0 1)

#print axioms tv
end Elementary
end LTF.CHOICE
