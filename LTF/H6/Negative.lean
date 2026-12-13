import LTF.H6.Atoms
import LTF.H6.Join
import LTF.H6.Tower

/-! Construct actual negative nodes without introducing stray signs.
A negative universal stores a witness satisfying the fixed selector,
and its update is exactly the one tested by the positive clause. -/
namespace LTF.H6.Choice
open Laver.Arith
open LTF.A.Model
open Diagonal (atom Lookup)
variable {M : Type} [Ops M]

def Negative (D : M → Prop) (W : Choices M) (c e : M) : Prop :=
  ∀ b, ∃ p s, mark p c e ∧ ¬ mark s c e ∧ Mask D W b p s

variable [IsPA M] {D : M → Prop} {W : Choices M} {b p s c e : M}

/-- Trim positives to the visited support before inserting a negative
node. This also handles masks that already contain that node. -/
theorem appendNegative (f : Mask D W b p s) (old : mark p c e → ¬ mark s c e)
    (fresh : ∀ t u, Join.Extends p s t u → ¬ mark u c e → Join.Row D W b t u c e) :
    ∃ t u, mark t c e ∧ ¬ mark u c e ∧ Mask D W b t u := by
  obtain ⟨j,hj⟩ := Diagonal.singleton c e
  obtain ⟨t,ht⟩ := Join.combine p j
  obtain ⟨u,hu⟩ := Join.signs p s p s
  have no : ¬ mark u c e := by
    intro h
    rcases (hu _ _).mp h with ⟨a,z⟩|⟨a,z⟩ <;> exact old a z
  have ext : Join.Extends p s t u := by
    intro q v h
    refine ⟨(ht _ _).mpr (.inl h),fun k => (hu _ _).mpr (.inl ⟨h,k⟩),?_⟩
    intro k
    exact ((hu _ _).mp k).elim And.right And.right
  refine ⟨t,u,(ht _ _).mpr (.inr ((hj _ _).mpr ⟨rfl,rfl⟩)),no,?_⟩
  intro q v h
  rcases (ht _ _).mp h with g|g
  · exact Join.relay f ext q v g
  obtain ⟨rfl,rfl⟩ := (hj _ _).mp g
  exact fresh _ _ ext no

private theorem negRow (seen : mark p c e) (law : mark s (negCode c) e ↔ ¬ mark s c e) :
    Join.Row D W b p s (negCode c) e := by
  refine ⟨.neg c,?_,?_,?_⟩
  · intro i j x y _ _
    constructor
    · intro h
      have k : 2 = 0 := num_inj.mp (pair_inj h).1
      omega
    · intro h
      have k : 2 = 1 := num_inj.mp (pair_inj h).1
      omega
  · intro a
    constructor
    · intro h
      have eq : c = a := (pair_inj (pair_inj h).2).1
      subst a
      exact ⟨seen,law⟩
    · intro y h
      have k : 2 = 3 := num_inj.mp (pair_inj h).1
      omega
  · intro i y h
    have k : 2 = 4 := num_inj.mp (pair_inj h).1
    omega

theorem negate (h : Negative D W c e) : Positive D W (negCode c) e := by
  intro b
  obtain ⟨p,s,seen,no,f⟩ := h b
  apply Join.append f
  · intro old
    exact (((f _ _ old).2.2.1 c).1 rfl).2.mpr no
  · intro t u ext yes
    have child := ext c e seen
    exact negRow child.1 ⟨fun _ y => no (child.2.mpr y),fun _ => yes⟩

theorem negativeNeg (h : Positive D W c e) : Negative D W (negCode c) e := by
  intro b
  obtain ⟨p,s,seen,yes,f⟩ := h b
  apply appendNegative f
  · intro old k
    exact ((((f _ _ old).2.2.1 c).1 rfl).2.mp k) yes
  · intro t u ext no
    have child := ext c e seen
    exact negRow child.1 ⟨fun k => (no k).elim,fun k => (k (child.2.mp yes)).elim⟩

private theorem counterRow {i y x v : M} (dx : D x) (wx : W i y e x)
    (hv : Next e i x v) (seen : mark p y v) (bad : ¬ mark s y v)
    (no : ¬ mark s (atom 4 i y) e) : Join.Row D W b p s (atom 4 i y) e := by
  refine ⟨.all i y,?_,?_,?_⟩
  · intro j k a d _ _
    constructor
    · intro h
      have z : 4 = 0 := num_inj.mp (pair_inj h).1
      omega
    · intro h
      have z : 4 = 1 := num_inj.mp (pair_inj h).1
      omega
  · intro a
    constructor
    · intro h
      have z : 4 = 2 := num_inj.mp (pair_inj h).1
      omega
    · intro d h
      have z : 4 = 3 := num_inj.mp (pair_inj h).1
      omega
  · intro j a h
    have h₁ : i = j := (pair_inj (pair_inj h).2).1
    have h₂ : y = a := (pair_inj (pair_inj (pair_inj h).2).2).1
    subst j a
    exact ⟨fun yes => (no yes).elim,fun _ => ⟨x,dx,wx,v,hv,seen,bad⟩⟩

theorem negativeAll {i y x v : M} (dx : D x) (wx : W i y e x)
    (hv : Next e i x v) (h : Negative D W y v) :
    Negative D W (atom 4 i y) e := by
  intro b
  obtain ⟨p,s,seen,bad,f⟩ := h b
  apply appendNegative f
  · intro old yes
    obtain ⟨u,hu,_,pos⟩ := ((f _ _ old).2.2.2 i y rfl).1 yes x (.inr wx) dx
    obtain rfl := nextUnique hv hu
    exact bad pos
  · intro t u ext no
    have child := ext y v seen
    exact counterRow dx wx hv child.1 (fun k => bad (child.2.mpr k)) no

theorem notAllNot (i : M)
    (covered : ∀ e x, Lookup e i x → W i (negCode (atom 0 i i)) e x) :
    Valid D W (negCode (atom 4 i (negCode (atom 0 i i)))) := by
  intro e he
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  obtain ⟨v,hv⟩ := nextExists e i x
  have dx := he _ _ hx
  apply negate
  apply negativeAll dx (covered e x hx) hv
  apply negativeNeg
  exact reflexive i v (Assignment.preserves he dx hv.1)

theorem exclude (h : Positive D W c e) (g : Negative D W c e) : False := by
  obtain ⟨_,_,a,k,f⟩ := h (num 0)
  obtain ⟨_,_,d,l,r⟩ := g (num 0)
  exact l ((agree f r c e a d).mp k)

theorem negIff : Positive D W (negCode c) e ↔ Negative D W c e := by
  refine ⟨?_,negate⟩
  intro h b
  obtain ⟨p,s,g,k,f⟩ := h b
  obtain ⟨v,law⟩ := ((f _ _ g).2.2.1 c).1 rfl
  exact ⟨p,s,v,law.mp k,f⟩

/-- Uniform denial of simultaneous positive signs under the same
admissible assignment. This uses the full internal formation range. -/
theorem noClashPA {n : Nat} (w : Form 4) (h c e : Term n) :
    Proof [] (.imp (positiveF w h c e)
      (.neg (positiveF w h (B.Internal.nodeT 2 [c]) e))) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat,sat_positive,sat,sat_positive]
  exact fun yes no => exclude yes (negIff.mp no)

#print axioms notAllNot
#print axioms noClashPA

/-- Negated universal with an actual negative witness. The selector
admits the former value of an arbitrary, possibly nonstandard name. -/
theorem notAllNotPA {n : Nat} (h i : Term n) :
    Proof [] (validF Tower.selector h (negativeT (atomT 4 i (negativeT (atomT 0 i i))))) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat_valid,val_negative,val_atom,val_negative,val_atom]
  apply notAllNot
  intro e x hx
  exact Tower.available (val ρ i) _ e (val ρ i) x hx

#print axioms notAllNotPA
end LTF.H6.Choice
