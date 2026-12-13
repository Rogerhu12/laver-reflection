import LTF.H6.FreeGen
import LTF.H6.Connectives

/-!
# Introducing connectives using partial decisions

The two rules for a true implication require a decision on only one
of its children. A false implication uses both decisions, merged
before the completion is considered.
-/
namespace LTF.H6.Free.Intro
open LTF.A.Model
open Choice (Choices negCode)
open Diagonal (atom)
open BoolSigns (conjCode existsCode)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M} {a b e : M}

theorem deny (p : Positive D W a e) : Negative D W (negCode a) e := by
  intro k
  obtain ⟨u,v,m,h⟩ := p k
  refine ⟨u,v,m,fun t g => iff_of_false ?_ id⟩
  have q := g.atCode (lt_succ.mpr (.inl (Choice.negSmall a)))
  exact fun no => (g.neg (lt_succ_self _)).mp no ((h t q).mpr trivial)

theorem negate (p : Negative D W a e) : Positive D W (negCode a) e := by
  intro k
  obtain ⟨u,v,m,h⟩ := p k
  refine ⟨u,v,m,fun t g => iff_true_intro ?_⟩
  have q := g.atCode (lt_succ.mpr (.inl (Choice.negSmall a)))
  exact (g.neg (lt_succ_self _)).mpr (h t q).mp

theorem left (p : Negative D W a e) : Positive D W (atom 3 a b) e := by
  intro k
  obtain ⟨u,v,m,h⟩ := p k
  refine ⟨u,v,m,fun t g => iff_true_intro ?_⟩
  have q := g.atCode (lt_succ.mpr (.inl (Choice.leftSmall 3 a b)))
  exact (g.imp (lt_succ_self _)).mpr fun yes => ((h t q).mp yes).elim

theorem right (p : Positive D W b e) : Positive D W (atom 3 a b) e := by
  intro k
  obtain ⟨u,v,m,h⟩ := p k
  refine ⟨u,v,m,fun t g => iff_true_intro ?_⟩
  have q := g.atCode (lt_succ.mpr (.inl (Choice.rightSmall 3 a b)))
  exact (g.imp (lt_succ_self _)).mpr fun _ => (h t q).mpr trivial

theorem denyImp (p : Positive D W a e) (n : Negative D W b e) :
    Negative D W (atom 3 a b) e := by
  intro k
  obtain ⟨u,v,m,h⟩ := p k
  obtain ⟨r,s,d,j⟩ := n k
  obtain ⟨i,o,mask,l,r'⟩ := merge m d
  refine ⟨i,o,mask,fun t g => iff_of_false ?_ id⟩
  have qa := g.atCode (lt_succ.mpr (.inl (Choice.leftSmall 3 a b)))
  have qb := g.atCode (lt_succ.mpr (.inl (Choice.rightSmall 3 a b)))
  exact fun imp => (j.mono r' t qb).mp
    ((g.imp (lt_succ_self _)).mp imp ((h.mono l t qa).mpr trivial))

theorem both (p : Positive D W a e) (q : Positive D W b e) :
    Positive D W (conjCode a b) e :=
  negate (denyImp p (deny q))

theorem witness {i x v : M} (dx : D x) (wx : W i (negCode a) e x)
    (hv : Choice.Next e i x v) (p : Positive D W a v) :
    Positive D W (existsCode i a) e :=
  negate (negativeAll dx wx hv (deny p))

#print axioms left
#print axioms right
#print axioms both
#print axioms witness
end LTF.H6.Free.Intro
