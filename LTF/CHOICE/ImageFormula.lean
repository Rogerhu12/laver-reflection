import LTF.CHOICE.Scope
import LTF.TOP3.Instance
import LTF.G.Pure

/-! An open pure predicate with parameters in the image of a map
is represented by an ordinary formula. The finite set of parameter
slots is disjoint from all active binders. -/
namespace LTF.CHOICE
open G B.Fm
variable {X Y Γ : Type} [Scope Y Γ]

def Elementary (r : X → X → Prop) (s : Y → Y → Prop) (f : X → Y) :=
  ∀ (a : Nat → X) (p : B.Fm), Holds r a p ↔ Holds s (fun i => f (a i)) p

namespace ImageFormula
variable {s : Y → Y → Prop} {f : X → Y} {m n k : Nat}
  {L : Γ → (Nat → Y) → Prop} {P Q : Γ → Prop}

def Fill (f : X → Y) (m k : Nat) (a : Nat → X) (b : Nat → Y) :=
  ∀ i, m ≤ i → i < k → b i = f (a i)

def Slots (f : X → Y) (n : Nat) (L : Γ → (Nat → Y) → Prop) :=
  ∀ v : Γ → Y, SlotVar f v → (∃ x, ∀ z, v z = f x) ∨
    ∃ i, i < n ∧ ∀ z b, L z b → b i = v z

def Stable (n : Nat) (L : Γ → (Nat → Y) → Prop) :=
  ∀ z b, L z b → ∀ i, n ≤ i → ∀ y, L z (setAt b i y)

def Bind (n : Nat) (L : Γ → (Nat → Y) → Prop) (z : Y × Γ) (b : Nat → Y) :=
  b n = z.1 ∧ L z.2 b

theorem Slots.bind (h : Slots f n L) : Slots f (n+1) (Bind n L) := by
  intro v d
  cases SlotVar.extended d with
  | param x => exact .inl ⟨x,fun _ => rfl⟩
  | top => exact .inr ⟨n,Nat.lt_succ_self _,fun _ _ t => t.1⟩
  | wk t =>
    rcases h _ t with ⟨x,b⟩|⟨i,m,a⟩
    · exact .inl ⟨x,fun z => b z.2⟩
    exact .inr ⟨i,by omega,fun z e d => a z.2 e d.2⟩

theorem Stable.bind (h : Stable n L) : Stable (n+1) (Bind n L) := by
  intro z b u i hi y
  exact ⟨by rw [setAt,if_neg (by omega : n ≠ i)]; exact u.1,h _ _ u.2 _ (by omega) y⟩

def Express (s : Y → Y → Prop) (f : X → Y) (n : Nat)
    (L : Γ → (Nat → Y) → Prop) (P : Γ → Prop) :=
  ∀ m, n ≤ m → ∃ k, m ≤ k ∧ ∃ (a : Nat → X) (p : B.Fm),
    ∀ z b, L z b → Fill f m k a b → (Holds s b p ↔ P z)

theorem position (x₀ : X) (h : Slots f n L) {v : Γ → Y} (d : SlotVar f v) (m : Nat) :
    ∃ i x, ∀ z b, L z b → b m = f x → b i = v z := by
  rcases h v d with ⟨x,g⟩|⟨i,_,g⟩
  · exact ⟨m,x,fun z _ _ t => t.trans (g z).symm⟩
  exact ⟨i,x₀,fun z b h _ => g z b h⟩

theorem atomic (x₀ : X) (h : Slots f n L) {u v : Γ → Y} (a : SlotVar f u) (b : SlotVar f v)
    (R : Y → Y → Prop) (p : Nat → Nat → B.Fm)
    (c : ∀ i j g, Holds s g (p i j) ↔ R (g i) (g j)) :
    Express s f n L (fun z => R (u z) (v z)) := by
  intro m _
  obtain ⟨i,x,g⟩ := position x₀ h a m
  obtain ⟨j,y,l⟩ := position x₀ h b (m+1)
  refine ⟨m+2,by omega,fun q => if q = m then x else y,p i j,?_⟩
  intro z t d fill
  have hx : t m = f x := by simpa using fill m (by omega) (by omega)
  have hy : t (m+1) = f y := by simpa using fill (m+1) (by omega) (by omega)
  rw [c,g z t d hx,l z t d hy]

theorem Express.neg (p : Express s f n L P) : Express s f n L (fun z => ¬ P z) := by
  intro m h
  obtain ⟨k,l,a,q,u⟩ := p m h
  exact ⟨k,l,a,.neg q,fun z b d t => not_congr (u z b d t)⟩

theorem Express.imp (p : Express s f n L P) (q : Express s f n L Q) :
    Express s f n L (fun z => P z → Q z) := by
  intro m h
  obtain ⟨k,l,a,v,u⟩ := p m h
  obtain ⟨r,t,b,w,g⟩ := q k (Nat.le_trans h l)
  refine ⟨r,by omega,fun i => if i < k then a i else b i,.imp v w,?_⟩
  intro z d h' c
  have h₁ : Fill f m k a d := by
    intro i low high
    simpa only [if_pos high] using c i low (by omega)
  have h₂ : Fill f k r b d := by
    intro i low high
    simpa only [if_neg (Nat.not_lt.mpr low)] using c i (by omega) high
  exact imp_congr (u z d h' h₁) (g z d h' h₂)

theorem Express.all {A : Γ → Y → Prop} (h : Stable n L)
    (p : Express s f (n+1) (Bind n L) (fun z => A z.2 z.1)) :
    Express s f n L (fun z => ∀ x, A z x) := by
  intro m low
  obtain ⟨k,l,a,v,u⟩ := p (m+1) (by omega)
  refine ⟨k,by omega,a,.all n v,?_⟩
  intro z d j c
  rw [Holds]
  apply forall_congr'
  intro y
  apply u (y,z) (setAt d n y) ⟨by simp [setAt],h z d j _ (Nat.le_refl _) y⟩
  intro i hi t
  rw [setAt,if_neg (by omega : i ≠ n)]
  exact c i (by omega) t

#print axioms Express.all
end ImageFormula
end LTF.CHOICE
