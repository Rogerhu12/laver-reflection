import LTF.H6.ReadBound
import LTF.H6.Scope

/-!
# Small witnesses separating unequal bottom names

Two finite names can be separated below one of their own codes.
An infinite ordinal and a finite name y are separated by the finite
ordinal indexed by the code y. Two infinite ordinals are separated
by the smaller ordinal. The same budget then works for every body.
-/
namespace LTF.H6.Separator
open LTF.A.Model
open LTF.H6.Names (domain mem ord)
open LTF.H6.FiniteGraph (FiniteName)
open LTF.H6.Tower (cap lim)
variable {M : Type} [Ops M] [IsPA M] {x y z b i k : M}

theorem shape (dx : domain x (num 0)) :
    FiniteName x ∨ ∃ i k, x = ord i k ∧ lt (num 0) i := by
  rcases Names.inspect dx with ⟨j,l,e,_⟩|⟨j,_,p⟩|⟨s,e,_,_⟩|⟨j,_,p⟩
  · rcases zero_le j with d|d
    · exact .inr ⟨j,l,e,d⟩
    · exact .inl (.inl ⟨l,d.symm ▸ e⟩)
  · exact (not_lt_zero _ p).elim
  · exact .inl (.inr ⟨s,e⟩)
  · exact (not_lt_zero _ p).elim

theorem member_lt (dx : domain x (num 0)) (f : FiniteName x) (e : mem z x) : lt z x :=
  FiniteGraph.finite_lt (w := ⟨x,dx⟩) (y := ⟨z,Names.initial dx e⟩) f e

theorem finite (dx : domain x (num 0)) (dy : domain y (num 0))
    (fx : FiniteName x) (fy : FiniteName y) (bx : lt x b) (by' : lt y b)
    (ne : x ≠ y) :
    ∃ z, domain z (num 0) ∧ lt z (cap b) ∧ ¬ (mem z x ↔ mem z y) := by
  have d : ∃ z, ¬ (mem z x ↔ mem z y) := by
    apply Classical.byContradiction
    exact fun h => ne (Names.extensional dx dy (fun z =>
      Classical.byContradiction fun m => h ⟨z,m⟩))
  obtain ⟨z,bad⟩ := d
  refine ⟨z,?_,?_,bad⟩
  · by_cases e : mem z x
    · exact Names.initial dx e
    · exact Names.initial dy (Classical.byContradiction fun f => bad (iff_of_false e f))
  · apply lt_trans _ (Tower.lt_cap _)
    by_cases e : mem z x
    · exact lt_trans (member_lt dx fx e) bx
    have t : mem z y := Classical.byContradiction fun f => bad (iff_of_false e f)
    exact lt_trans (member_lt dy fy t) by'

theorem cross (dy : domain y (num 0)) (fy : FiniteName y) (by' : lt y b)
    (hi : lt (num 0) i) :
    ∃ z, domain z (num 0) ∧ lt z (cap b) ∧ mem z (ord i k) ∧ ¬ mem z y := by
  let z := ord (num 0) y
  have yz : lt y z := snd_lt_pair _ _
  refine ⟨z,Names.finite_dom _ _,?_,Names.comparable.mpr (.inl hi),?_⟩
  · rw [show z = pair (num 0) y from Names.numeral_label y]
    exact pair_lt_pair (zero_lt_succ _)
      (lt_trans by' (lt_trans (lt_succ_self _) (lt_succ_self _)))
  · exact fun p => lt_asymm yz (member_lt dy fy p)

theorem small (dx : domain x (num 0)) (dy : domain y (num 0))
    (bx : lt x b) (by' : lt y b) (ne : x ≠ y) :
    ∃ z, domain z (num 0) ∧ lt z (cap b) ∧ ¬ (mem z x ↔ mem z y) := by
  rcases shape dx with fx|⟨a,c,rfl,ha⟩
  · rcases shape dy with fy|⟨j,l,rfl,hj⟩
    · exact finite dx dy fx fy bx by' ne
    obtain ⟨z,dz,bz,m,n⟩ := cross (k := l) dx fx bx hj
    exact ⟨z,dz,bz,fun eq => n (eq.mpr m)⟩
  · rcases shape dy with fy|⟨j,l,rfl,hj⟩
    · obtain ⟨z,dz,bz,m,n⟩ := cross (k := c) dy fy by' ha
      exact ⟨z,dz,bz,fun eq => n (eq.mp m)⟩
    rcases (Names.lex a c j l).resolve_left ne with m|m
    · exact ⟨_,dx,lt_trans bx (Tower.lt_cap _),fun eq =>
        Names.irrefl_ord _ _ (eq.mpr m)⟩
    · exact ⟨_,dy,lt_trans by' (Tower.lt_cap _),fun eq =>
        Names.irrefl_ord _ _ (eq.mp m)⟩

theorem selected {e i j : M} (u body : M)
    (hx : Diagonal.Lookup e i x) (hy : Diagonal.Lookup e j y)
    (dx : domain x (num 0)) (dy : domain y (num 0)) (ne : x ≠ y) :
    ∃ z, domain z (num 0) ∧ Choice.chart Tower.selector u body e z ∧
      ¬ (mem z x ↔ mem z y) := by
  obtain ⟨z,dz,bz,bad⟩ := small dx dy (Scope.smallLabel body hx) (Scope.smallLabel body hy) ne
  exact ⟨z,dz,(Tower.eligible ..).mpr ⟨lt_trans bz (Tower.lt_cap _),
    fun h _ => Names.mono dz (zero_le h)⟩,bad⟩

#print axioms small
#print axioms selected
end LTF.H6.Separator
