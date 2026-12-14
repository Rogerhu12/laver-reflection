import LTF.TOP1.HeightConstruction
import LTF.H6.LiftBuild

/-! T1-R: internal height bounds for bit-coded bags.
Ranks are lexicographic ordinal labels, and both the support and the
values may be nonstandard. The maximum is obtained by PA induction,
not external finite recursion. -/
namespace LTF.TOP1.HeightCode
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
variable {M : Type} [Ops M]

def OrdCode (v : M) := ∃ i k, v = ord i k
def LeCode (v w : M) := v = w ∨ mem v w
def NextCode (v w : M) := ∃ i k, v = ord i k ∧ w = ord i (S k)

variable [IsPA M]

theorem compare {v w : M} (hv : OrdCode v) (hw : OrdCode w) :
    v = w ∨ mem v w ∨ mem w v := by
  obtain ⟨i,k,rfl⟩ := hv
  obtain ⟨j,l,rfl⟩ := hw
  exact Names.lex i k j l

theorem trans {u v w : M} (hw : OrdCode w) (a : LeCode u v)
    (b : LeCode v w) : LeCode u w := by
  rcases a with rfl | uv
  · exact b
  rcases b with rfl | vw
  · exact .inr uv
  obtain ⟨i,k,rfl⟩ := hw
  exact .inr (Names.transOrd vw uv)

theorem antisymm {u v : M} (hv : OrdCode v) (a : LeCode u v)
    (b : LeCode v u) : u = v := by
  rcases a with eq | uv
  · exact eq
  rcases b with eq | vu
  · exact eq.symm
  obtain ⟨i,k,rfl⟩ := hv
  exact (Names.irrefl_ord i k (Names.transOrd uv vu)).elim

theorem nextTotal {v : M} (hv : OrdCode v) : ∃ w, NextCode v w := by
  obtain ⟨i,k,rfl⟩ := hv
  exact ⟨ord i (S k),i,k,rfl,rfl⟩

theorem nextUnique {v w z : M} (a : NextCode v w) (b : NextCode v z) :
    w = z := by
  obtain ⟨i,k,e,rfl⟩ := a
  obtain ⟨j,l,f,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := Names.ord_inj (e.symm.trans f)
  rfl

theorem nextView {v w z : M} (a : NextCode v w) (hz : OrdCode z) :
    mem z w ↔ LeCode z v := by
  obtain ⟨i,k,rfl,rfl⟩ := a
  obtain ⟨j,l,rfl⟩ := hz
  constructor
  · intro e
    rcases Names.comparable.mp e with small | ⟨eq,h⟩
    · exact .inr (Names.comparable.mpr (.inl small))
    · subst j
      rcases lt_succ.mp h with small | same
      · exact .inr (Names.comparable.mpr (.inr ⟨rfl,small⟩))
      · exact .inl (congrArg (ord i) same)
  · rintro (eq | edge)
    · rw [eq]
      exact Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩)
    · rcases Names.comparable.mp edge with small | ⟨same,h⟩
      · exact Names.comparable.mpr (.inl small)
      · exact Names.comparable.mpr (.inr ⟨same,lt_trans h (lt_succ_self _)⟩)

def Maximum (t s v : M) :=
  (∃ x, bit s x ∧ mark t x v) ∧
  ∀ x w, bit s x → mark t x w → LeCode w v

def MaxPrefix (t s n : M) :=
  (∀ x, lt x n → ¬ bit s x) ∨
  ∃ x v, lt x n ∧ bit s x ∧ mark t x v ∧
    ∀ y w, lt y n → bit s y → mark t y w → LeCode w v

private theorem maxDef (t s : M) : Definable (MaxPrefix t s) := by
  have md := FiniteGraph.memDef (M := M)
  unfold MaxPrefix LeCode bit mark pair S
  definable

theorem prefixMaximum (t s n : M)
    (total : ∀ x, bit s x → ∃ v, mark t x v)
    (ordinals : ∀ x v, mark t x v → OrdCode v)
    (unique : ∀ x v w, mark t x v → mark t x w → v = w) :
    MaxPrefix t s n := by
  apply induction_on n (maxDef t s)
  · exact .inl (fun x hx => (not_lt_zero x hx).elim)
  · intro i ih
    by_cases bi : bit s i
    · obtain ⟨v,mv⟩ := total i bi
      rcases ih with no | ⟨x,w,xi,bx,mw,le⟩
      · refine .inr ⟨i,v,lt_succ_self _,bi,mv,?_⟩
        intro y z yi byy mz
        rcases lt_succ.mp yi with small | rfl
        · exact (no y small byy).elim
        · exact .inl (unique i z v mz mv)
      · have ov := ordinals i v mv
        have ow := ordinals x w mw
        by_cases wv : LeCode w v
        · refine .inr ⟨i,v,lt_succ_self _,bi,mv,?_⟩
          intro y z yi byy mz
          rcases lt_succ.mp yi with small | rfl
          · exact trans ov (le y z small byy mz) wv
          · exact .inl (unique i z v mz mv)
        · have vw : LeCode v w := by
            rcases compare ow ov with eq | less | greater
            · exact (wv (.inl eq)).elim
            · exact (wv (.inr less)).elim
            · exact .inr greater
          refine .inr ⟨x,w,lt_succ.mpr (.inl xi),bx,mw,?_⟩
          intro y z yi byy mz
          rcases lt_succ.mp yi with small | rfl
          · exact le y z small byy mz
          · rw [unique i z v mz mv]
            exact vw
    · rcases ih with no | ⟨x,w,xi,bx,mw,le⟩
      · refine .inl (fun y yi byy => ?_)
        rcases lt_succ.mp yi with small | rfl
        · exact no y small byy
        · exact bi byy
      · refine .inr ⟨x,w,lt_succ.mpr (.inl xi),bx,mw,?_⟩
        intro y z yi byy mz
        rcases lt_succ.mp yi with small | rfl
        · exact le y z small byy mz
        · exact (bi byy).elim

theorem maximum (t s : M)
    (total : ∀ x, bit s x → ∃ v, mark t x v)
    (ordinals : ∀ x v, mark t x v → OrdCode v)
    (unique : ∀ x v w, mark t x v → mark t x w → v = w)
    (nonempty : ∃ x, bit s x) : ∃ v, Maximum t s v := by
  rcases prefixMaximum t s s total ordinals unique with no | ⟨x,v,_,bx,mv,le⟩
  · obtain ⟨x,bx⟩ := nonempty
    exact (no x (Names.bit_lt bx) bx).elim
  · exact ⟨v,⟨x,bx,mv⟩,fun y w byy mw => le y w (Names.bit_lt byy) byy mw⟩

theorem maximumUnique {t s v w : M} (a : Maximum t s v)
    (b : Maximum t s w) (ordinals : ∀ x q, mark t x q → OrdCode q) :
    v = w := by
  obtain ⟨x,bx,mv⟩ := a.1
  obtain ⟨y,byy,mw⟩ := b.1
  exact antisymm (ordinals y w mw) (b.2 x v bx mv) (a.2 y w byy mw)

#print axioms nextView
#print axioms prefixMaximum
#print axioms maximum
#print axioms maximumUnique
end LTF.TOP1.HeightCode
