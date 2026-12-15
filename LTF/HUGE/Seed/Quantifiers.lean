import LTF.HUGE.Seed.Boolean

/-! Universal transfer uses just the Tarski–Vaught test on the target. A missing instance supplies a missing instance in the image. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {P Q R S : Γ → Prop}
namespace Parallel
variable {F H : Γ → X → Prop}

theorem all (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∀ x, r x V → F t x) (fun t => ∀ y, r y W → H t y) where
  transfer := by
    intro a b link
    constructor
    · intro h y m
      apply Classical.byContradiction
      intro no
      have test : TypedPure (Inside r W) E.move (fun t : Obj r W => ¬ H b t.val) := by
        apply TypedPure.neg
        apply d.formula (f := fun t : Obj r W => (t.val,b))
        exact ⟨⟨_,.root,fun _ => rfl⟩,A.fixed link⟩
      obtain ⟨x,k⟩ := E.tv _ test ⟨⟨y,m⟩,no⟩
      exact k ((d.transfer (a := (x.val,a)) (b := ((E.move x).val,b))
        ⟨E.graph x,link⟩).mp (h _ x.property))
    intro h x m
    obtain ⟨y,t⟩ := E.total m
    exact (d.transfer (a := (x,a)) (b := (y,b)) ⟨t,link⟩).mpr (h _ (E.ran t))
  formula := by
    intro D inst f t
    have eq : (fun a => ∀ y, r y W → H (f a) y) =
        (fun a => ∀ y : Obj r W, H (f a) y.val) :=
      funext fun _ => propext ⟨fun h y => h _ y.property,fun h y m => h ⟨y,m⟩⟩
    rw [eq]
    apply TypedPure.all
    apply d.formula (f := fun v : Obj r W × D => (v.1.val,f v.2))
    exact ⟨⟨_,.top,fun _ => rfl⟩,A.lift t⟩

theorem ex (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∃ x, r x V ∧ F t x) (fun t => ∃ y, r y W ∧ H t y) := by
  apply (all (F := fun t y => ¬ F t y) (H := fun t y => ¬ H t y) d.neg).neg.congr
  · intro t
    exact ⟨fun k => Classical.byContradiction fun no => k fun x m h => no ⟨x,m,h⟩,
      fun ⟨x,m,h⟩ k => k _ m h⟩
  intro t
  exact ⟨fun k => Classical.byContradiction fun no => k fun x m h => no ⟨x,m,h⟩,
    fun ⟨x,m,h⟩ k => k _ m h⟩

theorem onSet (n : Name A h k)
    (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∀ x, r x (h t) → F t x) (fun t => ∀ y, r y (k t) → H t y) := by
  apply (all (F := fun t x => r x (h t) → F t x) (H := fun t y => r y (k t) → H t y)
    ((mem .top n.wk).imp d)).adjust
  · exact fun _ l => ⟨fun g x m => g x (E.src.down (n.low l) m) m,fun g x _ => g x⟩
  exact fun _ l => ⟨fun g x m => g x (E.tgt.down (n.high l) m) m,fun g x _ => g x⟩

theorem inSet (n : Name A h k)
    (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∃ x, r x (h t) ∧ F t x) (fun t => ∃ y, r y (k t) ∧ H t y) := by
  apply (ex (F := fun t x => r x (h t) ∧ F t x) (H := fun t y => r y (k t) ∧ H t y)
    ((mem .top n.wk).both d)).adjust
  · exact fun _ l => ⟨fun ⟨x,_,p⟩ => ⟨x,p⟩,
      fun ⟨x,m,g⟩ => ⟨x,E.src.down (n.low l) m,m,g⟩⟩
  exact fun _ l => ⟨fun ⟨x,_,p⟩ => ⟨x,p⟩,
    fun ⟨x,m,g⟩ => ⟨x,E.tgt.down (n.high l) m,m,g⟩⟩

#print axioms all
#print axioms inSet
end Parallel

end LTF.HUGE.Standard.Seed
