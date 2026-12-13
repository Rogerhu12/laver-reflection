import LTF.G.World

namespace LTF.G
variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {L : Level r} {M : Level s} {i : α → β}

/-- Instances of transfer for two fixed formulas on labels. -/
structure Lift (L : Level r) (M : Level s) (i : α → β) : Prop where
  good : ∀ x, W r x ↔ W s (i x)
  same : ∀ x y, Sim r x y ↔ Sim s (i x) (i y)

def Lift.map (J : Lift L M i) : L.World → M.World :=
  Quotient.lift (fun a : {x // W r x} => M.cls (i a.val) ((J.good _).mp a.property))
    (fun a b h => M.eq_cls.mpr ((J.same a.val b.val).mp h))

theorem Lift.map_cls (J : Lift L M i) (x : α) (hx : W r x) :
    J.map (L.cls x hx) = M.cls (i x) ((J.good x).mp hx) := rfl

theorem Lift.inj (J : Lift L M i) {X Y : L.World} (h : J.map X = J.map Y) :
    X = Y := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  rw [J.map_cls,J.map_cls] at h
  exact L.eq_cls.mpr ((J.same x y).mpr (M.eq_cls.mp h))

/-- Additional data for the inclusion, as opposed to the shift. -/
structure Adj (L : Level r) (M : Level s) (i : α → β) : Prop extends Lift L M i where
  edges : ∀ x y, r x y ↔ s (i x) (i y)
  down : ∀ x v, s v (i x) → ∃ u, i u = v
  bounds : Row s (fun v => ∃ x, i x = v)
  trim : Slice s (W s)

def Sub (r : α → α → Prop) (x y : α) := ∀ u, r u x → r u y

namespace Adj
variable (A : Adj L M i)

abbrev inc (D : Adj L M i) := D.toLift.map

theorem trace (X : L.World) (Z : M.World) :
    M.mem Z (A.inc X) ↔ ∃ U, L.mem U X ∧ A.inc U = Z := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  constructor
  · intro e
    obtain ⟨v,hv,t,k⟩ := M.mem_cls.mp e
    obtain ⟨u,rfl⟩ := A.down x v t
    exact ⟨L.cls u ((A.good u).mpr hv),L.edge ((A.edges u x).mpr t),k⟩
  · rintro ⟨U,e,rfl⟩
    obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp e
    exact M.edge ((A.edges u x).mp t)

theorem mem_iff (U X : L.World) : M.mem (A.inc U) (A.inc X) ↔ L.mem U X := by
  constructor
  · intro e
    obtain ⟨V,p,q⟩ := (A.trace X _).mp e
    exact A.toLift.inj q ▸ p
  · exact fun e => (A.trace X _).mpr ⟨U,e,rfl⟩

def RangeSet (Y : M.World) := ∀ Z, M.mem Z Y ↔ ∃ X, A.inc X = Z

theorem boundary : ∃ Y, A.RangeSet Y ∧ Closed M.mem Y := by
  obtain ⟨b,hb⟩ := A.bounds
  obtain ⟨t,ht⟩ := A.trim b
  have wt : W s t := W.up (fun v e => ((ht v).mp e).2)
  have eq : A.RangeSet (M.cls t wt) := by
    intro Z
    constructor
    · intro e
      obtain ⟨v,hv,d,rfl⟩ := M.mem_cls.mp e
      obtain ⟨x,rfl⟩ := (hb v).mp ((ht v).mp d).1
      exact ⟨L.cls x ((A.good x).mpr hv),rfl⟩
    · rintro ⟨X,rfl⟩
      obtain ⟨x,hx,rfl⟩ := L.rep X
      exact M.edge ((ht (i x)).mpr ⟨(hb _).mpr ⟨x,rfl⟩,(A.good x).mp hx⟩)
  refine ⟨_,eq,?_⟩
  intro U e V d
  obtain ⟨X,rfl⟩ := (eq U).mp e
  obtain ⟨T,_,h⟩ := (A.trace X V).mp d
  exact (eq V).mpr ⟨T,h⟩

/-- The cut is made on raw old representatives with an upper-level parameter. -/
def HighCut (Z : M.World) :=
  Slice r (L.Pull (fun U => M.mem (A.inc U) Z))

theorem descend {X : L.World} {Z : M.World} (cut : A.HighCut Z)
    (sub : Sub M.mem Z (A.inc X)) : ∃ T, A.inc T = Z := by
  obtain ⟨T,ht⟩ := L.separate (P := fun U => M.mem (A.inc U) Z) cut X
  refine ⟨T,M.extensional ?_⟩
  intro V
  constructor
  · intro e
    obtain ⟨U,p,rfl⟩ := (A.trace T V).mp e
    exact ((ht U).mp p).2
  · intro e
    obtain ⟨U,p,rfl⟩ := (A.trace X V).mp (sub V e)
    exact (A.trace T _).mpr ⟨U,(ht U).mpr ⟨p,e⟩,rfl⟩

theorem powerAbove (X : L.World) (high : ∀ Z, A.HighCut Z)
    (cut : Slice s (M.Pull (fun Z => Sub M.mem Z (A.inc X)))) :
    Row M.mem (fun Z => Sub M.mem Z (A.inc X)) := by
  obtain ⟨Y,rangeY,_⟩ := A.boundary
  obtain ⟨P,hp⟩ := M.separate cut Y
  exact ⟨P,fun Z => (hp Z).trans
    ⟨And.right,fun h => ⟨(rangeY Z).mpr (A.descend (high Z) h),h⟩⟩⟩

end Adj
#check Adj.boundary
#check Adj.descend
#print axioms Adj.powerAbove
end LTF.G
