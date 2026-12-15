import LTF.HUGE.Seed.Maps
import LTF.HUGE.Seed.Ordinal

/-! Bijections between these sets already belong to the rank level. Thus failure of every smaller bijection transfers without restricting the external test. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def InjectiveValues (r : X → X → Prop) (f a b : X) :=
  ∀ i, r i a → ∀ j, r j a → ∀ t, r t b → Reads r f i t ∧ Reads r f j t → i = j

theorem bijection_iff {f : X} :
    ((MapsTo r f a b ∧ ∀ t, r t b → ∃ i, r i a ∧ Reads r f i t) ∧
      InjectiveValues r f a b) ↔ Bijection r f a b :=
  ⟨fun h => ⟨h.1,fun i mi j mj t q => h.2 i mi j mj t (h.1.1.2.2 i t q.1) q⟩,
    fun h => ⟨h.1,fun i mi j mj t _ => h.2 i mi j mj t⟩⟩

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

theorem bijection (f : Name A h k) (a : Name A l m) (b : Name A p q) :
    Parallel A (fun i => Bijection r (h i) (l i) (p i))
      (fun i => Bijection r (k i) (m i) (q i)) := by
  simp only [← bijection_iff,InjectiveValues]
  apply both
  · apply both (maps f a b)
    apply onSet b
    apply inSet a.wk
    exact .reads f.wk.wk .top Name.top.wk
  apply onSet a
  apply onSet a.wk
  apply onSet b.wk.wk
  exact .imp (.both (.reads f.wk.wk.wk Name.top.wk.wk .top)
    (.reads f.wk.wk.wk Name.top.wk .top)) (.eq Name.top.wk.wk Name.top.wk)

theorem equinumerous (a : Name A l m) (b : Name A p q) :
    Parallel A (fun i => ∃ f, Bijection r f (l i) (p i))
      (fun i => ∃ f, Bijection r f (m i) (q i)) := by
  have d : Parallel A (fun i => ∃ f, r f V ∧ Bijection r f (l i) (p i))
      (fun i => ∃ f, r f W ∧ Bijection r f (m i) (q i)) := by
    apply ex
    exact .bijection .top a.wk b.wk
  apply d.adjust
  · exact fun _ u => ⟨fun ⟨f,_,g⟩ => ⟨f,g⟩,fun ⟨f,g⟩ =>
      ⟨f,E.src.graph (a.low u) (b.low u) g.1.1,g⟩⟩
  exact fun _ u => ⟨fun ⟨f,_,g⟩ => ⟨f,g⟩,fun ⟨f,g⟩ =>
    ⟨f,E.tgt.graph (a.high u) (b.high u) g.1.1,g⟩⟩

theorem card (w : Name A h k) (a : Name A l m) :
    Parallel A (fun i => CardinalAbove r (h i) (l i)) (fun i => CardinalAbove r (k i) (m i)) := by
  unfold CardinalAbove
  apply both (ord a)
  apply both (mem w a)
  apply onSet a
  exact .neg (.equinumerous .top a.wk)
end Parallel

theorem Shift.bijection (D : Shift r V W e) {f g : X}
    (u : Reads r e f g) (h : Reads r e a b) (t : Reads r e x y) :
    Bijection r f a x ↔ Bijection r g b y :=
  Parallel.closed (E := D) (.bijection (.param u) (.param h) (.param t))

theorem Shift.card (D : Shift r V W e) (h : Reads r e a b) (t : Reads r e x y) :
    CardinalAbove r a x ↔ CardinalAbove r b y :=
  Parallel.closed (E := D) (.card (.param h) (.param t))

#print axioms Shift.card

end LTF.HUGE.Standard.Seed
