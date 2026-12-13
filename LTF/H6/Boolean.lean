import LTF.H6.Negative

/-! Boolean closure of diagrams for the common selector.
The operations merge the visited subdiagrams and preserve both signs.
All four variables in a mask are PA-model elements. -/
namespace LTF.H6.BoolSigns
open LTF.A.Model
open Choice (Choices Mask Atoms Connectives Binders Positive Negative negCode)
open Diagonal (Lookup atom)

variable {M : Type} [Ops M]

def Realizes (D : M → Prop) (W : Choices M) (e c : M) (P : Prop) :=
  ∀ b, ∃ p s, mark p c e ∧ (mark s c e ↔ P) ∧ Mask D W b p s

def Decided (D : M → Prop) (W : Choices M) (e c : M) :=
  Positive D W c e ∨ Negative D W c e

variable {D : M → Prop} {W : Choices M} {b p s a c e : M} {P Q : Prop}

theorem Realizes.yes (f : Realizes D W e c P) (x : P) : Positive D W c e := by
  intro k
  obtain ⟨t,u,i,j,g⟩ := f k
  exact ⟨t,u,i,j.mpr x,g⟩

theorem Realizes.no (f : Realizes D W e c P) (x : ¬ P) : Negative D W c e := by
  intro k
  obtain ⟨t,u,i,j,g⟩ := f k
  exact ⟨t,u,i,fun h => x (j.mp h),g⟩

theorem Realizes.decided (f : Realizes D W e c P) : Decided D W e c := by
  by_cases x : P
  · exact .inl (f.yes x)
  · exact .inr (f.no x)

theorem ofYes (f : Positive D W c e) (x : P) : Realizes D W e c P := by
  intro k
  obtain ⟨t,u,i,j,g⟩ := f k
  exact ⟨t,u,i,⟨fun _ => x,fun _ => j⟩,g⟩

theorem ofNo (f : Negative D W c e) (x : ¬ P) : Realizes D W e c P := by
  intro k
  obtain ⟨t,u,i,j,g⟩ := f k
  exact ⟨t,u,i,iff_of_false j x,g⟩

theorem Decided.realized (f : Decided D W e c) : ∃ P, Realizes D W e c P := by
  rcases f with y|n
  · exact ⟨True,ofYes y trivial⟩
  · exact ⟨False,ofNo n id⟩

variable [IsPA M]

theorem Realizes.neg (f : Realizes D W e c P) : Realizes D W e (negCode c) (¬ P) := by
  by_cases x : P
  · exact ofNo (Choice.negativeNeg (f.yes x)) (fun k => k x)
  · exact ofYes (Choice.negate (f.no x)) x

private theorem implicationRow (ha : mark p a e) (hc : mark p c e)
    (law : mark s (atom 3 a c) e ↔ (mark s a e → mark s c e)) :
    Join.Row D W b p s (atom 3 a c) e := by
  refine ⟨.imp a c,?_,?_,?_⟩
  · intro i j x y _ _
    constructor
    · intro h
      have k : 3 = 0 := num_inj.mp (pair_inj h).1
      omega
    · intro h
      have k : 3 = 1 := num_inj.mp (pair_inj h).1
      omega
  · intro x
    constructor
    · intro h
      have k : 3 = 2 := num_inj.mp (pair_inj h).1
      omega
    · intro y h
      have h₁ : a = x := (pair_inj (pair_inj h).2).1
      have h₂ : c = y := (pair_inj (pair_inj (pair_inj h).2).2).1
      subst x y
      exact ⟨ha,hc,law⟩
  · intro i y h
    have k : 3 = 4 := num_inj.mp (pair_inj h).1
    omega

/-- At an implication the two antecedent diagrams may overlap at
arbitrarily many nodes. Agreement at each overlap keeps the union valid. -/
theorem Realizes.imp (f : Realizes D W e a P) (g : Realizes D W e c Q) :
    Realizes D W e (atom 3 a c) (P → Q) := by
  intro k
  obtain ⟨p,s,ha,pa,fa⟩ := f k
  obtain ⟨t,u,hc,qc,gc⟩ := g k
  obtain ⟨r,v,m,l,d⟩ := Join.merge fa gc
  obtain ⟨va,sa⟩ := l _ _ ha
  obtain ⟨vc,sc⟩ := d _ _ hc
  have atA := sa.symm.trans pa
  have atC := sc.symm.trans qc
  have act : (mark v a e → mark v c e) ↔ (P → Q) := imp_congr atA atC
  have old (h : mark r (atom 3 a c) e) : mark v (atom 3 a c) e ↔ (P → Q) :=
    (((m _ _ h).2.2.1 a).2 c rfl).2.2.trans act
  have step (x y : M) (ext : Join.Extends r v x y)
      (h : mark y (atom 3 a c) e ↔ (P → Q)) :
      Join.Row D W k x y (atom 3 a c) e := by
    obtain ⟨xa,ya⟩ := ext _ _ va
    obtain ⟨xc,yc⟩ := ext _ _ vc
    exact implicationRow xa xc (h.trans (imp_congr
      (atA.symm.trans ya) (atC.symm.trans yc)))
  by_cases h : P → Q
  · obtain ⟨x,y,hx,hy,w⟩ := Join.append m (q := atom 3 a c) (v := e)
      (fun z => (old z).mpr h)
      (fun x y ext yes => step x y ext ⟨fun _ => h,fun _ => yes⟩)
    exact ⟨x,y,hx,⟨fun _ => h,fun _ => hy⟩,w⟩
  · obtain ⟨x,y,hx,hy,w⟩ := Choice.appendNegative m (c := atom 3 a c) (e := e)
      (fun z k => h ((old z).mp k))
      (fun x y ext no => step x y ext (iff_of_false no h))
    exact ⟨x,y,hx,iff_of_false hy h,w⟩

private theorem atomAt {i j : M} {t : Nat} (low : t < 2)
    (ctor : Choice.Constructor (atom t i j))
    (cmp : ∀ x y, Lookup e i x → Lookup e j y →
      (t = 0 → (P ↔ x = y)) ∧ (t = 1 → (P ↔ Names.mem x y))) :
    Realizes D W e (atom t i j) P := by
  obtain ⟨r,m⟩ := Diagonal.singleton (atom t i j) e
  have seen := (m _ _).mpr ⟨rfl,rfl⟩
  have sign : ∃ s, mark s (atom t i j) e ↔ P := by
    by_cases h : P
    · exact ⟨r,fun _ => h,fun _ => seen⟩
    · exact ⟨num 0,iff_of_false (fun k => not_lt_zero _ (Names.bit_lt k)) h⟩
  obtain ⟨s,law⟩ := sign
  intro k
  refine ⟨r,s,seen,law,?_⟩
  intro d v g
  obtain ⟨rfl,rfl⟩ := (m _ _).mp g
  refine ⟨ctor,?_,?_,?_⟩
  · intro u w x y hx hy
    constructor
    · intro eq
      have z : t = 0 := num_inj.mp (pair_inj eq).1
      obtain rfl : i = u := (pair_inj (pair_inj eq).2).1
      obtain rfl : j = w := (pair_inj (pair_inj (pair_inj eq).2).2).1
      exact law.trans ((cmp x y hx hy).1 z)
    · intro eq
      have z : t = 1 := num_inj.mp (pair_inj eq).1
      obtain rfl : i = u := (pair_inj (pair_inj eq).2).1
      obtain rfl : j = w := (pair_inj (pair_inj (pair_inj eq).2).2).1
      exact law.trans ((cmp x y hx hy).2 z)
  · intro x
    constructor
    · intro h
      have z : t = 2 := num_inj.mp (pair_inj h).1
      omega
    · intro y h
      have z : t = 3 := num_inj.mp (pair_inj h).1
      omega
  · intro i y h
    have z : t = 4 := num_inj.mp (pair_inj h).1
    omega

theorem eqRealized {i j x y : M} (hx : Lookup e i x) (hy : Lookup e j y) :
    Realizes D W e (atom 0 i j) (x = y) := by
  apply atomAt (by decide) (.eq i j)
  intro u v a b
  rw [Diagonal.unique a hx,Diagonal.unique b hy]
  exact ⟨fun _ => Iff.rfl,fun g => (Nat.zero_ne_one g).elim⟩

theorem memRealized {i j x y : M} (hx : Lookup e i x) (hy : Lookup e j y) :
    Realizes D W e (atom 1 i j) (Names.mem x y) := by
  apply atomAt (by decide) (.mem i j)
  intro u v a b
  rw [Diagonal.unique a hx,Diagonal.unique b hy]
  exact ⟨fun g => (Nat.zero_ne_one g.symm).elim,fun _ => Iff.rfl⟩

theorem equality (i j : M) : Decided D W e (atom 0 i j) := by
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
  exact (eqRealized hx hy).decided

theorem member (i j : M) : Decided D W e (atom 1 i j) := by
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  obtain ⟨y,hy⟩ := Diagonal.existsLookup e j
  exact (memRealized hx hy).decided

theorem Decided.neg (h : Decided D W e a) : Decided D W e (negCode a) := by
  obtain ⟨P,k⟩ := h.realized
  exact k.neg.decided

theorem Decided.imp (h : Decided D W e a) (g : Decided D W e c) :
    Decided D W e (atom 3 a c) := by
  obtain ⟨P,k⟩ := h.realized
  obtain ⟨Q,l⟩ := g.realized
  exact (k.imp l).decided

def kCode (a b : M) := atom 3 a (atom 3 b a)
def sCode (a b c : M) :=
  atom 3 (atom 3 a (atom 3 b c)) (atom 3 (atom 3 a b) (atom 3 a c))
def contraCode (a b : M) :=
  atom 3 (atom 3 (negCode b) (negCode a)) (atom 3 a b)

theorem K (ha : Decided D W e a) (hb : Decided D W e b) :
    Positive D W (kCode a b) e := by
  obtain ⟨P,f⟩ := ha.realized
  obtain ⟨Q,g⟩ := hb.realized
  exact (f.imp (g.imp f)).yes (fun p _ => p)

theorem Srule (ha : Decided D W e a) (hb : Decided D W e b) (hc : Decided D W e c) :
    Positive D W (sCode a b c) e := by
  obtain ⟨P,f⟩ := ha.realized
  obtain ⟨Q,g⟩ := hb.realized
  obtain ⟨R,h⟩ := hc.realized
  exact ((f.imp (g.imp h)).imp ((f.imp g).imp (f.imp h))).yes (fun u v p => u p (v p))

theorem contra (ha : Decided D W e a) (hb : Decided D W e b) :
    Positive D W (contraCode a b) e := by
  obtain ⟨P,f⟩ := ha.realized
  obtain ⟨Q,g⟩ := hb.realized
  exact ((g.neg.imp f.neg).imp (f.imp g)).yes
    (fun u p => Classical.byContradiction (fun nq => u nq p))

#print axioms Realizes.imp
#print axioms equality
#print axioms member
#print axioms K
#print axioms Srule
#print axioms contra

/-- Mere visits at all challenges decide a formula. This uses the
agreement theorem at different challenges, including zero. -/
theorem ofVisits (g : ∀ k, ∃ p s, mark p c e ∧ Mask D W k p s) :
    Decided D W e c := by
  obtain ⟨p,s,seen,f⟩ := g (num 0)
  by_cases h : mark s c e
  · left
    intro k
    obtain ⟨t,u,z,d⟩ := g k
    exact ⟨t,u,z,(Choice.agree f d c e seen z).mp h,d⟩
  · right
    intro k
    obtain ⟨t,u,z,d⟩ := g k
    exact ⟨t,u,z,fun yes => h ((Choice.agree f d c e seen z).mpr yes),d⟩

/-- This is a genuine limit of this interpretation. The unrestricted K
scheme requires totality even at arbitrary quantified formulas. -/
theorem k_iff :
    Positive D W (kCode a b) e ↔ Decided D W e a ∧ Decided D W e b := by
  refine ⟨?_,fun h => K h.1 h.2⟩
  intro h
  constructor
  · apply ofVisits
    intro k
    obtain ⟨p,s,v,_,d⟩ := h k
    have x := ((d _ _ v).2.2.1 a).2 (atom 3 b a) rfl
    exact ⟨p,s,x.1,d⟩
  · apply ofVisits
    intro k
    obtain ⟨p,s,v,_,d⟩ := h k
    have x := ((d _ _ v).2.2.1 a).2 (atom 3 b a) rfl
    have y := ((d _ _ x.2.1).2.2.1 b).2 a rfl
    exact ⟨p,s,y.1,d⟩

#print axioms k_iff
end LTF.H6.BoolSigns
