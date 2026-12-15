import LTF.CHOICE.LiftFinalReduction
import LTF.CHOICE.CollapseLowPair
import LTF.CHOICE.CollapseRank
import LTF.CHOICE.LiftRegularLimit

/-! A safe target puts every permitted ordered pair below its rank
cut. Small forcing gives a low representative for each such pair. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}
variable {ν : X}

structure Rise (P : Poset r) (S : Base r) (ν d k l pool : X) : Prop where
  safe : ∃ R T : Syntax.Predicate, ∃ x, Syntax.Universal Syntax.regularCode R ∧
    Syntax.Universal (Syntax.jumpCode R) T ∧ Syntax.Safe T r P.base P.graph d x ν
  level : Sub r (S.stage ν) pool
  keys : ∀ {H : P.Cond → Prop} (C : P.Context H),
    Product C.mem (C.eval d) (C.check S ν) (C.eval k)
  columns : ∀ {H : P.Cond → Prop} (C : P.Context H),
    Syntax.Columns C.mem (C.eval d) (C.check S ν) (C.eval l)

namespace Rise
variable (h : Rise P S ν d k l pool)
include h

theorem safeData : StrongAt S ν ∧ r P.base (S.stage ν) := by
  obtain ⟨_,_,_,_,_,a⟩ := h.safe
  obtain ⟨V,rank,m⟩ := a.1.2
  rw [S.stageEq a.1.1.1 rank] at m
  exact ⟨⟨a.1.1,m⟩,(a.lower S).1⟩

theorem ready (C : P.Context H) : Syntax.Ready C.mem (C.eval d) ∧ C.mem (C.eval d) (C.check S ν) := by
  obtain ⟨_,_,_,_,u,a⟩ := h.safe
  have b := a.jump S u C
  exact ⟨b.1,b.2.1⟩

theorem jump (C : P.Context H) {Q : Poset C.mem}
    (p : Presents C.mem (C.eval d) (C.eval k) (C.eval l) Q)
    {U : Q.Cond → Prop} (E : Q.Context U) :
    Syntax.Ready E.mem (E.check (C.base S) (C.check S ν)) := by
  obtain ⟨_,_,_,t,u,a⟩ := h.safe
  exact (a.jump S u C).apply (C.base S) t (h.keys C) (h.columns C) p E

theorem room (C : P.Context H) (z a b : C.Universe) (m : C.mem a (C.eval k))
    (v : Reads C.mem (C.eval l) a b) (o : OP C.mem a b z) : C.Inside pool z := by
  obtain ⟨⟨lim,reg⟩,sm⟩ := h.safeData
  let B := C.base S
  have lim' := C.checkLimit S ν lim
  obtain ⟨x,y,mx,my,e⟩ := (h.keys C _).mp m
  have lo := lim'.1.1 _ (h.ready C).2 _ mx
  have ma := pairLow B lim' (ordinalLow B lim'.1 lo) (ordinalLow B lim'.1 my) e
  have mb := valueLow B lim'.1 my
    (((Syntax.columnsIff B lim'.1).mp (h.columns C) y my x a mx e b).mp v)
  obtain ⟨u,mu,w⟩ := ((C.smallForcing S lim sm reg).1 z).mp (pairLow B lim' ma mb o)
  exact ⟨u,h.level u mu,w⟩

end Rise
#print axioms Rise.room
end LTF.CHOICE.Lift
