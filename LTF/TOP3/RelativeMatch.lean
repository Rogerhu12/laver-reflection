import LTF.TOP3.RelativeLook
import LTF.TOP3.RelativeLowerAlign

/-! Rejection of length discrepancies is transitive after two
time steps. Only the length already visible at the start of the
interval is pulled back from its endpoint. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

namespace Look
variable (A : Look P raw)

theorem refl (f : Front s h (S (num 0)) C) (o : P.ok (C (num 0)) x) :
    A.initial.holds (x,x) C := by
  intro j w k t
  have l := (f.map k).bound (zero_le _)
  obtain ⟨n,_,p,q⟩ := Or.elim t id id
  exact A.noHit (P.valid o w l) l (f.map k).start q p

theorem symm (d : A.initial.holds (x,y) C) : A.initial.holds (y,x) C :=
  fun j w k t => d j w k (Or.elim t Or.inr Or.inl)

theorem align (e : Trace L (S m) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (d : A.initial.holds (x,y) C) (u : Fits (C (num 0)) n)
    (t : A.test (C (num 0)) x n) :
    ∃ j G, Row T h j ∧ Trace L m (image T j C) G ∧
      A.test (T.action j (C (num 0))) (P.push j y) n := by
  have l := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  apply Classical.byContradiction
  intro no
  refine A.diff.clash (x := (x,y)) (e.stop.cut k) ⟨e.keep a,e.keep b⟩ ?_
    (e.retain (A := A.initial) k a b d)
  refine .inl ⟨n,u.mono l,A.up a l (e.stop.bound (zero_le _)) t,?_⟩
  intro j w q yes
  obtain ⟨G,p⟩ := e.beforeLast a w q
  have uv := u.mono (T.act_ge (le_of_lt (e.start.bound (zero_le _))) j)
  exact no ⟨j,G,w,p,A.down (p.okAt b w) (T.act_mono l) q uv yes⟩

private theorem compare (e : Trace L (S m) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z)
    (d : A.initial.holds (x,y) C) (f : A.initial.holds (y,z) C)
    (h : A.gap (C (num 0)) x z) : False := by
  obtain ⟨n,o,t,bad⟩ := h
  obtain ⟨j,G,w,p,q⟩ := A.align e k a b d o t
  have g := o.mono (T.act_ge (le_of_lt (e.start.bound (zero_le _))) j)
  exact A.diff.clash (x := (P.push j y,P.push j z)) (p.start.cut k)
    ⟨p.okAt b w,p.okAt c w⟩ (.inl ⟨n,g,q,A.absentMove c w bad⟩)
    (p.shift (A := A.initial) e.start k b c w f)

theorem after (e : Trace L (S (S m)) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z)
    (d : A.initial.holds (x,y) C) (f : A.initial.holds (y,z) C) :
    A.initial.holds (x,z) D := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,G,w,p,t⟩ := e.openAt (w := (x,z)) A.diff
    (lt_of_lt_of_le (lt_succ_self _) k) ⟨a,c⟩ no
  have x' := p.okAt a w
  have y' := p.okAt b w
  have z' := p.okAt c w
  have d' := p.shift (A := A.initial) e.start k a b w d
  have f' := p.shift (A := A.initial) e.start k b c w f
  exact Or.elim t (A.compare p k x' y' z' d' f')
    (A.compare p k z' y' x' (A.symm f') (A.symm d'))

#print axioms after
end Look
end LTF.TOP3.Command.Relative
