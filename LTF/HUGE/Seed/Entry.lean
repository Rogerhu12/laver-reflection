import LTF.HUGE.Seed.Membership

/-! The two intermediate Kuratowski sets are members of the pair. The value of every graph entry lies below the graph's rank. -/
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

private theorem op_iff :
    (∃ u, r u c ∧ ∃ v, r v c ∧ G.Double r a a u ∧ G.Double r a b v ∧ G.Double r u v c) ↔
    G.OP r a b c := by
  constructor
  · exact fun ⟨u,_,v,_,g⟩ => ⟨u,v,g⟩
  rintro ⟨u,v,g,d,t⟩
  exact ⟨u,(t u).mpr (.inl rfl),v,(t v).mpr (.inr rfl),g,d,t⟩

theorem op (a : Name A h k) (b : Name A l m) (c : Name A p q) :
    Parallel A (fun t => G.OP r (h t) (l t) (p t)) (fun t => G.OP r (k t) (m t) (q t)) := by
  simp only [← op_iff]
  apply inSet c
  apply inSet c.wk
  exact .both (.double a.wk.wk a.wk.wk Name.top.wk)
    (.both (.double a.wk.wk b.wk.wk .top) (.double Name.top.wk .top c.wk.wk))

theorem reads (a : Name A h k) (b : Name A l m) (c : Name A p q) :
    Parallel A (fun t => Reads r (h t) (l t) (p t)) (fun t => Reads r (k t) (m t) (q t)) := by
  unfold Reads
  apply inSet a
  exact .op b.wk c.wk .top

end Parallel

theorem Boundary.coords (D : Boundary r V) {f : X} (m : r f V) (g : Reads r f a b) :
    r a V ∧ r b V := by
  obtain ⟨p,mp,u,v,_,d,t⟩ := g
  have hv := D.down (D.down m mp) ((t v).mpr (.inr rfl))
  exact ⟨D.down hv ((d a).mpr (.inl rfl)),D.down hv ((d b).mpr (.inr rfl))⟩

theorem Parallel.value {F H : Γ → X → Prop} (a : Name A h k) (b : Name A l m)
    (d : Parallel A.bind (fun z => F z.2 z.1) (fun z => H z.2 z.1)) :
    Parallel A (fun t => ∃ x, Reads r (h t) (l t) x ∧ F t x)
      (fun t => ∃ y, Reads r (k t) (m t) y ∧ H t y) := by
  apply (Parallel.ex (F := fun t x => Reads r (h t) (l t) x ∧ F t x)
    (H := fun t y => Reads r (k t) (m t) y ∧ H t y)
    ((Parallel.reads a.wk b.wk .top).both d)).adjust
  · exact fun _ l => ⟨fun ⟨x,_,p⟩ => ⟨x,p⟩,
      fun ⟨x,m,g⟩ => ⟨x,(E.src.coords (a.low l) m).2,m,g⟩⟩
  exact fun _ l => ⟨fun ⟨x,_,p⟩ => ⟨x,p⟩,
    fun ⟨x,m,g⟩ => ⟨x,(E.tgt.coords (a.high l) m).2,m,g⟩⟩

theorem Shift.reads (S : Shift r V W e) {f g : X}
    (u : Reads r e f g) (h : Reads r e a b) (t : Reads r e x y) :
    Reads r f a x ↔ Reads r g b y :=
  Parallel.closed (E := S) (.reads (.param u) (.param h) (.param t))

#print axioms Parallel.value

end LTF.HUGE.Standard.Seed
