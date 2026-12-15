import LTF.RULES.SelfExtension

/-! The self-instantiation constraint is used at every binder body.
The body cutoff is exactly its successor, so the semantic obligation
descends with the syntax code. No coherence theorem is assumed here. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Choices Next)
open Free (Includes)
variable {M : Type} [Ops M] [IsPA M]

def Compatible (p s cut e t : M) :=
  Free.Compatible p s cut e t ∧ SelfExtension.Law cut t

def Forces (p s c e : M) (P : Prop) :=
  ∀ t, Compatible p s (S c) e t → (bit t c ↔ P)

def Binders (D : M → Prop) (W : Choices M) (b p s c e : M) :=
  ∀ i y, c = atom 4 i y →
    (mark p c e → ∀ x, (lt x b ∨ W i y e x) → D x →
      ∃ v, Next e i x v ∧ Forces p s y v True) ∧
    (mark s c e → ∃ x, D x ∧ W i y e x ∧
      ∃ v, Next e i x v ∧ Forces p s y v False)

def Row (D : M → Prop) (W : Choices M) (b p s c e : M) :=
  Free.Leaf c ∧ Free.Atoms p s c e ∧ Binders D W b p s c e

def Mask (D : M → Prop) (W : Choices M) (b p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e → Row D W b p s c e

def Positive (D : M → Prop) (W : Choices M) (c e : M) :=
  ∀ b, ∃ p s, Mask D W b p s ∧ Forces p s c e True

def Negative (D : M → Prop) (W : Choices M) (c e : M) :=
  ∀ b, ∃ p s, Mask D W b p s ∧ Forces p s c e False

def Valid (D : M → Prop) (W : Choices M) (c : M) :=
  ∀ e, Assignment.Admissible D e → Positive D W c e

def Live (D : M → Prop) (W : Choices M) (p s : M) :=
  ∀ b, ∃ u v, Mask D W b u v ∧ Includes p s u v

variable {D : M → Prop} {W : Choices M}
variable {b k p s u v c e cut t : M} {P : Prop}

theorem Compatible.restrict (table : Compatible p s cut e t) (small : le k cut) :
    Compatible p s k e t :=
  ⟨table.1.restrict small,table.2.restrict small⟩

theorem Compatible.atCode (table : Compatible p s cut e t) (small : lt c cut) :
    Compatible p s (S c) e t :=
  table.restrict (succ_le_of_lt small)

theorem Compatible.pull (table : Compatible u v cut e t) (keep : Includes p s u v) :
    Compatible p s cut e t :=
  ⟨table.1.pull keep,table.2⟩

theorem Forces.mono (forced : Forces p s c e P) (keep : Includes p s u v) :
    Forces u v c e P :=
  fun t table => forced t (table.pull keep)

theorem fromForces (forced : Free.Forces p s c e P) : Forces p s c e P :=
  fun t table => forced t table.1

theorem byPositive (hit : mark p c e) : Forces p s c e True :=
  fromForces (Free.byPositive hit)

theorem byNegative (hit : mark s c e) : Forces p s c e False :=
  fromForces (Free.byNegative hit)

theorem Mask.leaf (mask : Mask D W b p s) (c e : M)
    (hit : mark p c e ∨ mark s c e) : Free.Leaf c :=
  (mask c e hit).1

theorem weakenBound (mask : Mask D W b p s) (small : le k b) : Mask D W k p s := by
  intro c e hit
  obtain ⟨leaf,atoms,bind⟩ := mask c e hit
  refine ⟨leaf,atoms,?_⟩
  intro i y eq
  exact ⟨fun yes x hx => (bind i y eq).1 yes x
    (hx.imp_left (fun low => lt_of_lt_of_le low small)),(bind i y eq).2⟩

theorem zeroMask (D : M → Prop) (W : Choices M) (b : M) :
    Mask D W b (num 0) (num 0) := by
  intro c e hit
  exact (not_lt_zero _ (Names.bit_lt (hit.elim id id))).elim

theorem fromMask (mask : Free.Mask D W b p s) : Mask D W b p s := by
  intro c e hit
  obtain ⟨leaf,atoms,bind⟩ := mask c e hit
  refine ⟨leaf,atoms,?_⟩
  intro i y eq
  constructor
  · intro yes x can domain
    obtain ⟨v,next,forced⟩ := (bind i y eq).1 yes x can domain
    exact ⟨v,next,fromForces forced⟩
  · intro no
    obtain ⟨x,domain,can,v,next,forced⟩ := (bind i y eq).2 no
    exact ⟨x,domain,can,v,next,fromForces forced⟩

theorem fromPositive (source : Free.Positive D W c e) : Positive D W c e := by
  intro b
  obtain ⟨p,s,mask,forced⟩ := source b
  exact ⟨p,s,fromMask mask,fromForces forced⟩

theorem fromNegative (source : Free.Negative D W c e) : Negative D W c e := by
  intro b
  obtain ⟨p,s,mask,forced⟩ := source b
  exact ⟨p,s,fromMask mask,fromForces forced⟩

theorem fromValid (source : Free.Valid D W c) : Valid D W c :=
  fun e admitted => fromPositive (source e admitted)

theorem selfInst (i a e : M) : Positive D W (atom 3 (atom 4 i a) a) e := by
  intro b
  refine ⟨num 0,num 0,zeroMask D W b,?_⟩
  intro t table
  exact iff_true_intro ((table.1.imp (lt_succ_self _)).mpr
    (table.2 i a (lt_trans (Choice.leftSmall 3 (atom 4 i a) a) (lt_succ_self _))))

theorem selfInstValid (i a : M) : Valid D W (atom 3 (atom 4 i a) a) :=
  fun e _ => selfInst i a e

#print axioms fromMask
#print axioms fromValid
#print axioms selfInstValid
end LTF.RULES.SelfInner
