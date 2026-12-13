import LTF.H6.Choice

/-! Compatible diagrams at a fixed challenge can be merged. Only
visited signs contribute to the merged sign mask, so a stray positive
bit in an unvisited position cannot change the answer. -/
namespace LTF.H6.Join
open LTF.A.Model
open Choice
open Diagonal (atom)
variable {M : Type} [Ops M]
variable {D : M → Prop} {W : Choices M} {b p s t u a d : M}

def Extends (p s t u : M) :=
  ∀ c e, mark p c e → mark t c e ∧ (mark s c e ↔ mark u c e)

def Row (D : M → Prop) (W : Choices M) (b p s c e : M) :=
  Constructor c ∧ Atoms s c e ∧ Connectives p s c e ∧ Binders D W b p s c e

theorem relay (f : Mask D W b p s) (ext : Extends p s t u) (c e : M)
    (h : mark p c e) : Row D W b t u c e := by
  obtain ⟨ctor,atoms,conn,bind⟩ := f c e h
  have sign := (ext c e h).2
  refine ⟨ctor,?_,?_,?_⟩
  · intro i j x y hx hy
    have atom := atoms i j x y hx hy
    exact ⟨fun eq => sign.symm.trans (atom.1 eq),fun eq => sign.symm.trans (atom.2 eq)⟩
  · intro x
    constructor
    · intro eq
      obtain ⟨markX,neg⟩ := (conn x).1 eq
      have k := ext x e markX
      exact ⟨k.1,sign.symm.trans (neg.trans (not_congr k.2))⟩
    · intro y eq
      obtain ⟨mx,my,imp⟩ := (conn x).2 y eq
      have hx := ext x e mx
      have hy := ext y e my
      exact ⟨hx.1,hy.1,sign.symm.trans (imp.trans (imp_congr hx.2 hy.2))⟩
  · intro i y eq
    constructor
    · intro yes x hx low
      obtain ⟨v,change,seen,pos⟩ := (bind i y eq).1 (sign.mpr yes) x hx low
      have k := ext y v seen
      exact ⟨v,change,k.1,k.2.mp pos⟩
    · intro no
      obtain ⟨x,dx,hx,v,change,seen,bad⟩ := (bind i y eq).2 (fun k => no (sign.mp k))
      have k := ext y v seen
      exact ⟨x,dx,hx,v,change,k.1,fun pos => bad (k.2.mpr pos)⟩

variable [IsPA M]

theorem combine (p t : M) : ∃ a, ∀ c e, mark a c e ↔ mark p c e ∨ mark t c e := by
  have dp : Definable (fun z => bit p z ∨ bit t z) := by
    unfold bit pair S
    definable
  obtain ⟨a,k,_⟩ := Names.code_of dp (add p t) (fun _ h =>
    h.elim (fun b => lt_of_lt_of_le (Names.bit_lt b) (le_add_right _ _))
      (fun b => lt_of_lt_of_le (Names.bit_lt b) (le_add_left _ _)))
  exact ⟨a,fun c e => k (pair c e)⟩

theorem signs (p s t u : M) :
    ∃ d, ∀ c e, mark d c e ↔ (mark p c e ∧ mark s c e) ∨ (mark t c e ∧ mark u c e) := by
  have dp : Definable (fun z => (bit p z ∧ bit s z) ∨ (bit t z ∧ bit u z)) := by
    unfold bit pair S
    definable
  obtain ⟨d,k,_⟩ := Names.code_of dp (add p t) (fun _ h =>
    h.elim (fun b => lt_of_lt_of_le (Names.bit_lt b.1) (le_add_right _ _))
      (fun b => lt_of_lt_of_le (Names.bit_lt b.1) (le_add_left _ _)))
  exact ⟨d,fun c e => k (pair c e)⟩

theorem merge (f : Mask D W b p s) (g : Mask D W b t u) :
    ∃ a d, Mask D W b a d ∧ Extends p s a d ∧ Extends t u a d := by
  obtain ⟨a,ha⟩ := combine p t
  obtain ⟨d,hd⟩ := signs p s t u
  have left : Extends p s a d := by
    intro c e h
    refine ⟨(ha _ _).mpr (.inl h),fun k => (hd _ _).mpr (.inl ⟨h,k⟩),?_⟩
    intro l
    rcases (hd _ _).mp l with ⟨_,yes⟩|⟨k,yes⟩
    · exact yes
    · exact (agree f g c e h k).mpr yes
  have right : Extends t u a d := by
    intro c e h
    refine ⟨(ha _ _).mpr (.inr h),fun k => (hd _ _).mpr (.inr ⟨h,k⟩),?_⟩
    intro l
    rcases (hd _ _).mp l with ⟨k,yes⟩|⟨_,yes⟩
    · exact (agree f g c e k h).mp yes
    · exact yes
  refine ⟨a,d,?_,left,right⟩
  intro c e h
  exact ((ha c e).mp h).elim (relay f left c e) (relay g right c e)

/-- Add an already justified positive node, preserving signs at all
existing nodes. If a mask already contains it, the caller proves its sign. -/
theorem append {q v : M} (f : Mask D W b p s) (old : mark p q v → mark s q v)
    (fresh : ∀ t u, Extends p s t u → mark u q v → Row D W b t u q v) :
    ∃ t u, mark t q v ∧ mark u q v ∧ Mask D W b t u := by
  obtain ⟨j,hj⟩ := Diagonal.singleton q v
  obtain ⟨t,ht⟩ := combine p j
  obtain ⟨u,hu⟩ := combine s j
  have yes := (hj q v).mpr ⟨rfl,rfl⟩
  have positive := (hu q v).mpr (.inr yes)
  have ext : Extends p s t u := by
    intro c e h
    refine ⟨(ht _ _).mpr (.inl h),fun k => (hu _ _).mpr (.inl k),?_⟩
    intro l
    rcases (hu _ _).mp l with g|g
    · exact g
    obtain ⟨rfl,rfl⟩ := (hj _ _).mp g
    exact old h
  refine ⟨t,u,(ht _ _).mpr (.inr yes),positive,?_⟩
  intro c e h
  rcases (ht _ _).mp h with g|g
  · exact relay f ext _ _ g
  obtain ⟨rfl,rfl⟩ := (hj _ _).mp g
  exact fresh _ _ ext positive

#print axioms merge
#print axioms append
end LTF.H6.Join
