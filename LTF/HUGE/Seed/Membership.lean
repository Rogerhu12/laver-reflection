import LTF.HUGE.Seed.Quantifiers

/-! Bounded formulas for subset, separation, singleton and successor. No parameters from outside the source level enter the transfer. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {P Q R S : Γ → Prop}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

theorem subset (a : Name A h k) (b : Name A l m) :
    Parallel A (fun t => G.Sub r (h t) (l t)) (fun t => G.Sub r (k t) (m t)) := by
  unfold G.Sub
  apply onSet a
  exact .mem .top b.wk

theorem empty (a : Name A h k) :
    Parallel A (fun t => EmptyAt r (h t)) (fun t => EmptyAt r (k t)) := by
  have t : Parallel A (fun i => ∀ x, r x (h i) → ¬ x = x)
      (fun i => ∀ x, r x (k i) → ¬ x = x) := by
    apply onSet a
    exact .neg (.eq .top .top)
  exact t.congr (fun _ => ⟨fun g x e => g x e rfl,fun g x e _ => g x e⟩)
    (fun _ => ⟨fun g x e => g x e rfl,fun g x e _ => g x e⟩)

private theorem sep_iff {P : X → Prop} :
    ((∀ x, r x a → r x b ∧ P x) ∧ (∀ x, r x b → P x → r x a)) ↔
      (∀ x, r x a ↔ r x b ∧ P x) :=
  ⟨fun g x => ⟨g.1 x,fun ⟨m,v⟩ => g.2 x m v⟩,
    fun g => ⟨fun x => (g x).mp,fun x m v => (g x).mpr ⟨m,v⟩⟩⟩

theorem cut {F H : Γ → X → Prop} (a : Name A h k) (b : Name A l m)
    (d : Parallel A.bind (fun t => F t.2 t.1) (fun t => H t.2 t.1)) :
    Parallel A (fun t => ∀ x, r x (h t) ↔ r x (l t) ∧ F t x)
      (fun t => ∀ x, r x (k t) ↔ r x (m t) ∧ H t x) := by
  simp only [← sep_iff]
  apply both
  · apply onSet a
    exact .both (.mem .top b.wk) d
  apply onSet b
  exact .imp d (.mem .top a.wk)

private theorem double_iff :
    (r a c ∧ r b c ∧ ∀ t, r t c → t = a ∨ t = b) ↔ G.Double r a b c :=
  ⟨fun h t => ⟨h.2.2 t,by rintro (rfl|rfl); exact h.1; exact h.2.1⟩,
    fun h => ⟨(h a).mpr (.inl rfl),(h b).mpr (.inr rfl),fun t => (h t).mp⟩⟩

theorem double (a : Name A h k) (b : Name A l m) (c : Name A p q) :
    Parallel A (fun t => G.Double r (h t) (l t) (p t))
      (fun t => G.Double r (k t) (m t) (q t)) := by
  simp only [← double_iff]
  apply both (mem a c)
  apply both (mem b c)
  apply onSet c
  exact .either (.eq .top a.wk) (.eq .top b.wk)

private theorem next_iff :
    (r a b ∧ G.Sub r a b ∧ ∀ x, r x b → r x a ∨ x = a) ↔ Next r a b :=
  ⟨fun h x => ⟨h.2.2 x,by rintro (g|rfl); exact h.2.1 _ g; exact h.1⟩,
    fun h => ⟨(h a).mpr (.inr rfl),fun x m => (h x).mpr (.inl m),fun x => (h x).mp⟩⟩

theorem next (a : Name A h k) (b : Name A l m) :
    Parallel A (fun t => Next r (h t) (l t)) (fun t => Next r (k t) (m t)) := by
  simp only [← next_iff]
  apply both (mem a b)
  apply both (subset a b)
  apply onSet b
  exact .either (.mem .top a.wk) (.eq .top a.wk)

#print axioms cut
#print axioms next
end Parallel

end LTF.HUGE.Standard.Seed
