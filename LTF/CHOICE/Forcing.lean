import LTF.CHOICE.Scope
import LTF.CHOICE.Panel

/-! Compositional forcing for formulas on the quotient. The relation
representing a formula is open. The truth lemma for negation uses a
ground set of conditions deciding whether that relation is attainable. -/
namespace LTF.CHOICE.Poset
open G Lift
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {S : Panel X Γ} {A B : Γ → Prop}

def Represents (C : P.Context H) (S : Panel X Γ) (A : Γ → Prop) :=
  ∃ R : Γ → X → Prop, S.Present r R ∧
    (∀ e, P.order.Open (fun p => R e p.val)) ∧
    ∀ e, A e ↔ ∃ p : P.Cond, H p ∧ R e p.val

variable {C : P.Context H}

theorem Represents.congr (d : Represents C S A) (h : ∀ e, A e ↔ B e) :
    Represents C S B := by
  rwa [← funext (fun e => propext (h e))]

theorem Represents.both (d : Represents C S A) (f : Represents C S B) :
    Represents C S (fun e => A e ∧ B e) := by
  obtain ⟨R,a,l,m⟩ := d
  obtain ⟨T,b,k,n⟩ := f
  refine ⟨fun e p => R e p ∧ T e p,?_,?_,?_⟩
  · intro Δ instScope v p h i
    exact .both (a h i) (b h i)
  · exact fun e _ _ u h => ⟨l e u h.1,k e u h.2⟩
  intro e
  simp only [m,n]
  constructor
  · rintro ⟨⟨p,x,y⟩,⟨q,w,z⟩⟩
    obtain ⟨s,t,i,j⟩ := C.gen.meet x w
    exact ⟨s,t,l e i y,k e j z⟩
  exact fun ⟨p,h,i,j⟩ => ⟨⟨p,h,i⟩,⟨p,h,j⟩⟩

def Avoids (P : Poset r) (Q : X → Prop) (p : X) :=
  ∀ q, P.Below q p → ¬ Q q

theorem chooseSide (C : P.Context H) (Q : X → Prop)
    (d : ∀ {Δ : Type} [Scope X Δ] {f : Δ → X}, SlotVar id f → TypedPure r id (fun e => Q (f e))) :
    ∃ p : P.Cond, H p ∧ (Q p.val ∨ P.Avoids Q p.val) := by
  let U := fun p => Q p ∨ P.Avoids Q p
  have f : TypedPure r id U := by
    unfold U Avoids
    apply TypedPure.either (d .root)
    apply TypedPure.all
    exact .imp (P.pureBelow .top (.wk .root)) (.neg (d .top))
  obtain ⟨p,m⟩ := C.gen.inhabited
  apply C.gen.meets (C.sep _ f) m
  intro q _
  by_cases e : ∃ t, P.Below t q.val ∧ Q t
  · obtain ⟨t,h,b⟩ := e
    exact ⟨⟨t,h.1⟩,h.2,.inl b⟩
  exact ⟨q,P.order.refl _,.inr (fun t h b => e ⟨t,h,b⟩)⟩

theorem Represents.neg (d : Represents C S A) :
    Represents C S (fun e => ¬ A e) := by
  obtain ⟨R,a,l,m⟩ := d
  refine ⟨fun e => P.Avoids (R e),?_,?_,?_⟩
  · intro Δ instScope v p h i
    unfold Avoids
    apply TypedPure.all
    exact .imp (P.pureBelow .top (.wk i)) (.neg (a (S.weaken h) .top))
  · intro e p q i k t h
    exact k t (h.trans (belowOfLe i) p.property)
  intro e
  simp only [m]
  constructor
  · intro no
    obtain ⟨p,b,u|u⟩ := chooseSide C (R e) (by
      intro Δ instScope v h
      exact a (S.const e) h)
    · exact (no ⟨p,b,u⟩).elim
    exact ⟨p,b,u⟩
  rintro ⟨p,h,k⟩ ⟨q,v,b⟩
  obtain ⟨t,_,i,j⟩ := C.gen.meet h v
  exact k _ (belowOfLe i) (l e j b)

theorem Represents.either (d : Represents C S A) (f : Represents C S B) :
    Represents C S (fun e => A e ∨ B e) := by
  obtain ⟨R,a,l,m⟩ := d
  obtain ⟨T,b,k,n⟩ := f
  refine ⟨fun e p => R e p ∨ T e p,?_,?_,?_⟩
  · intro Δ instScope v p h i
    exact .either (a h i) (b h i)
  · exact fun e _ _ u h => h.imp (l e u) (k e u)
  intro e
  simp only [m,n]
  constructor
  · rintro (⟨p,h,i⟩|⟨p,h,i⟩)
    · exact ⟨p,h,.inl i⟩
    exact ⟨p,h,.inr i⟩
  rintro ⟨p,h,i|i⟩
  · exact .inl ⟨p,h,i⟩
  exact .inr ⟨p,h,i⟩

theorem Represents.imp (d : Represents C S A) (f : Represents C S B) :
    Represents C S (fun e => A e → B e) := by
  apply (d.both f.neg).neg.congr
  intro e
  exact ⟨fun h u => Classical.byContradiction fun k => h ⟨u,k⟩,
    fun h p => p.2 (h p.1)⟩

theorem Represents.iff' (d : Represents C S A) (f : Represents C S B) :
    Represents C S (fun e => A e ↔ B e) :=
  ((d.imp f).both (f.imp d)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Represents.ex {U : X × Γ → Prop} (d : Represents C S.add U) :
    Represents C S (fun e => ∃ x, U (x,e)) := by
  obtain ⟨R,a,l,m⟩ := d
  refine ⟨fun e p => ∃ x, R (x,e) p,?_,?_,?_⟩
  · intro Δ instScope v p h i
    apply TypedPure.ex
    exact a (f := fun e : X × Δ => (e.1,v e.2)) ⟨.top,S.weaken h⟩ (.wk i)
  · rintro e p q j ⟨x,u⟩
    exact ⟨x,l _ j u⟩
  intro e
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨p,i,t⟩ := (m _).mp h
    exact ⟨p,i,x,t⟩
  exact fun ⟨p,i,x,t⟩ => ⟨x,(m _).mpr ⟨p,i,t⟩⟩

#print axioms Represents.neg
end LTF.CHOICE.Poset
