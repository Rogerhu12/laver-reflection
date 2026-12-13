import LTF.G.Adjacent
import LTF.G.Pure

namespace LTF.G
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {L : Level r} {M : Level s} {i : α → β}

def EmptyAt (r : α → α → Prop) (a : α) := ∀ z, ¬ r z a
def Next (r : α → α → Prop) (a b : α) := ∀ z, r z b ↔ r z a ∨ z = a
def InductiveSet (r : α → α → Prop) (t : α) :=
  (∃ a, r a t ∧ EmptyAt r a) ∧ ∀ a, r a t → ∃ b, r b t ∧ Next r a b
def ImageOf (r : α → α → Prop) (F : α → α → Prop) (a y : α) :=
  ∃ x, r x a ∧ F x y
def FunctionalOn (r : α → α → Prop) (F : α → α → Prop) (a : α) :=
  ∀ x, r x a → ∃ y, F x y ∧ ∀ z, F x z → z = y

namespace Level

theorem emptySet (L : Level r) (raw : ∃ x, EmptyAt r x) : ∃ X, EmptyAt L.mem X := by
  obtain ⟨x,h⟩ := raw
  have wx : W r x := W.up (fun y e => False.elim (h y e))
  refine ⟨L.cls x wx,?_⟩
  intro Z e
  obtain ⟨u,_,p,_⟩ := L.mem_cls.mp e
  exact h u p

theorem insertOne (L : Level r) (X Y : L.World) :
    Row L.mem (fun U => L.mem U X ∨ U = Y) := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  obtain ⟨p,hp⟩ := L.two y y
  obtain ⟨b,hb⟩ := L.join x p
  have wb : W r b := by
    apply W.up
    intro v e
    rcases (hb v).mp e with d | d
    · exact hx.down d L.toRows
    · have h := Or.elim ((hp v).mp d) id id
      exact h.symm ▸ hy
  refine ⟨L.cls b wb,fun U => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp e
    rcases (hb u).mp t with d | d
    · exact .inl (L.edge d)
    · have h := Or.elim ((hp u).mp d) id id
      subst u
      exact .inr rfl
  · rintro (e | rfl)
    · obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp e
      exact L.edge ((hb u).mpr (.inl t))
    · exact L.edge ((hb y).mpr (.inr ((hp y).mpr (.inl rfl))))
end Level

namespace Adj
variable (A : Adj L M i)

theorem empty_iff (X : L.World) : EmptyAt M.mem (A.inc X) ↔ EmptyAt L.mem X := by
  constructor
  · exact fun h Z e => h _ ((A.mem_iff Z X).mpr e)
  · intro h Z e
    obtain ⟨U,p,_⟩ := (A.trace X Z).mp e
    exact h U p

theorem next_iff (X Y : L.World) : Next M.mem (A.inc X) (A.inc Y) ↔ Next L.mem X Y := by
  constructor
  · intro h Z
    rw [← A.mem_iff Z Y, h (A.inc Z), A.mem_iff]
    exact or_congr Iff.rfl ⟨fun e => A.toLift.inj e,congrArg A.inc⟩
  · intro h Z
    constructor
    · intro e
      obtain ⟨U,p,rfl⟩ := (A.trace Y Z).mp e
      exact ((h U).mp p).imp (A.mem_iff U X).mpr (congrArg A.inc)
    · rintro (e | rfl)
      · obtain ⟨U,p,rfl⟩ := (A.trace X Z).mp e
        exact (A.mem_iff U Y).mpr ((h U).mpr (.inl p))
      · exact (A.mem_iff X Y).mpr ((h X).mpr (.inr rfl))

theorem infinity (tv : TV M.mem A.inc) (raw : ∃ x, EmptyAt r x) :
    ∃ Y, InductiveSet L.mem Y := by
  obtain ⟨Y,eq,_⟩ := A.boundary
  obtain ⟨X,hx⟩ := L.emptySet raw
  have hy : InductiveSet M.mem Y := by
    refine ⟨⟨A.inc X,(eq _).mpr ⟨X,rfl⟩,(A.empty_iff X).mpr hx⟩,?_⟩
    intro U e
    obtain ⟨T,rfl⟩ := (eq U).mp e
    obtain ⟨V,p⟩ := L.insertOne T T
    exact ⟨A.inc V,(eq _).mpr ⟨V,rfl⟩,(A.next_iff T V).mpr p⟩
  have pureInd : Pure M.mem A.inc (fun t => InductiveSet M.mem t) := by
    unfold InductiveSet EmptyAt Next
    g_pure
  obtain ⟨T,ht⟩ := tv _ pureInd ⟨Y,hy⟩
  obtain ⟨U,e,h⟩ := ht.1
  obtain ⟨B,b,rfl⟩ := (A.trace T U).mp e
  refine ⟨T,⟨B,b,(A.empty_iff B).mp h⟩,?_⟩
  intro Z z
  obtain ⟨V,v,d⟩ := ht.2 (A.inc Z) ((A.mem_iff Z T).mpr z)
  obtain ⟨C,c,rfl⟩ := (A.trace T V).mp v
  exact ⟨C,c,(A.next_iff Z C).mp d⟩

theorem sub_iff (X Y : L.World) : Sub M.mem (A.inc X) (A.inc Y) ↔ Sub L.mem X Y := by
  constructor
  · exact fun h U e => (A.mem_iff U Y).mp (h _ ((A.mem_iff U X).mpr e))
  · intro h V e
    obtain ⟨U,p,rfl⟩ := (A.trace X V).mp e
    exact (A.mem_iff U Y).mpr (h U p)

theorem power (tv : TV M.mem A.inc) (X : L.World) (high : ∀ Z, A.HighCut Z)
    (cut : Slice s (M.Pull (fun Z => Sub M.mem Z (A.inc X)))) :
    Row L.mem (fun Z => Sub L.mem Z X) := by
  have p : Pure M.mem A.inc (fun Y => ∀ V, M.mem V Y ↔ Sub M.mem V (A.inc X)) := by
    unfold Sub
    g_pure
  obtain ⟨Y,h⟩ := tv _ p (A.powerAbove X high cut)
  exact ⟨Y,fun U => (A.mem_iff U Y).symm.trans ((h (A.inc U)).trans (A.sub_iff U X))⟩

/-- The last two arguments specialize transfer to the matrix and to
uniqueness of outputs. The upper matrix can have parameters from below. -/
theorem replacement (tv : TV M.mem A.inc) (X : L.World)
    (F : L.World → L.World → Prop) (G : M.World → M.World → Prop)
    (matrix : Pure M.mem A.inc (fun z : M.World × (M.World × M.World) => G z.1 z.2.1))
    (cut : Slice s (M.Pull (ImageOf M.mem G (A.inc X))))
    (agree : ∀ U V, F U V ↔ G (A.inc U) (A.inc V))
    (transferUnique : ∀ U V, (∀ W, F U W → W = V) →
      ∀ Z, G (A.inc U) Z → Z = A.inc V)
    (fn : FunctionalOn L.mem F X) : Row L.mem (ImageOf L.mem F X) := by
  obtain ⟨Y,eq,_⟩ := A.boundary
  obtain ⟨T,ht⟩ := M.separate cut Y
  have img : ∀ Z, M.mem Z T ↔ ImageOf M.mem G (A.inc X) Z := by
    intro Z
    refine (ht Z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨B,b,d⟩ := e
    obtain ⟨U,u,rfl⟩ := (A.trace X B).mp b
    obtain ⟨V,_,p⟩ := fn U u
    exact (eq Z).mpr ⟨V,(transferUnique U V p Z d).symm⟩
  have p : Pure M.mem A.inc (fun t => ∀ z, M.mem z t ↔ ImageOf M.mem G (A.inc X) z) := by
    unfold ImageOf
    apply Pure.all
    apply Pure.iff'
    · g_pure
    apply Pure.ex
    apply Pure.both
    · g_pure
    exact matrix
  obtain ⟨C,c⟩ := tv _ p ⟨T,img⟩
  refine ⟨C,fun V => (A.mem_iff V C).symm.trans ((c (A.inc V)).trans ?_)⟩
  constructor
  · rintro ⟨B,b,d⟩
    obtain ⟨U,u,rfl⟩ := (A.trace X B).mp b
    exact ⟨U,u,(agree U V).mpr d⟩
  · rintro ⟨U,u,d⟩
    exact ⟨A.inc U,(A.mem_iff U X).mpr u,(agree U V).mp d⟩

end Adj

#check Adj.infinity
#check Adj.power
#check Adj.replacement
#print axioms Adj.infinity
#print axioms Adj.power
#print axioms Adj.replacement
end LTF.G
