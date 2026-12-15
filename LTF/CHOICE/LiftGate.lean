import LTF.CHOICE.Scope
import LTF.CHOICE.LiftCondition
import LTF.CHOICE.LiftPrefix

/-! First assemble names for the unconditional unions. The gate for a
coordinate records exactly the conditions witnessing legality of that
unconditional name. It is separated before any filter is fixed. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail bare g d k l n : X} {H : Q.Cond → Prop}

structure Parameters (X : Type) where
  sizes : X
  keys : X
  allowed : X

structure Params (A : Parameters X) (r : X → X → Prop) (i d k l : X) : Prop where
  sizes : ∀ x, Reads r A.sizes i x ↔ x = d
  keys : ∀ x, Reads r A.keys i x ↔ x = k
  allowed : ∀ x, Reads r A.allowed i x ↔ x = l

def Test (D : Network P) (A : Parameters X) (bare : X)
    (R : X → X → Quad X → X → Prop) (i p : X) :=
  ∃ b h d k l n, Reads r D.bases i b ∧ Reads r D.orders i h ∧
    Reads r A.sizes i d ∧ Reads r A.keys i k ∧ Reads r A.allowed i l ∧
    Reads r bare i n ∧ R b h (n,l,k,d) p

def PureTest (r : X → X → Prop) (R : X → X → Quad X → X → Prop) :=
  ∀ {Δ : Type} [Scope X Δ] {d g p : Δ → X} {f : Δ → Quad X},
    SlotVar id d → SlotVar id g → (quad X).allows f → SlotVar id p →
    TypedPure r id (fun e => R (d e) (g e) (f e) (p e))

theorem testFormula (D : Network P) (A : Parameters X) (bare : X)
    {R : X → X → Quad X → X → Prop} (dp : PureTest r R) :
    Formula r (Test D A bare R) := by
  intro Δ instScope i p hi hp
  unfold Test
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.ex
  have a := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hi)))))
  have t := SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk (SlotVar.wk hp)))))
  have b : SlotVar (id : X → X) (fun z : X × X × X × X × X × X × Δ => z.2.2.2.2.2.1) :=
    .wk (.wk (.wk (.wk (.wk .top))))
  have h : SlotVar (id : X → X) (fun z : X × X × X × X × X × X × Δ => z.2.2.2.2.1) :=
    .wk (.wk (.wk (.wk .top)))
  refine .both (TypedPure.reads (.param D.bases) a b) (.both (TypedPure.reads (.param D.orders) a h)
    (.both (TypedPure.reads (.param A.sizes) a (.wk (.wk (.wk .top))))
      (.both (TypedPure.reads (.param A.keys) a (.wk (.wk .top)))
        (.both (TypedPure.reads (.param A.allowed) a (.wk .top))
          (.both (TypedPure.reads (.param bare) a .top) ?_)))))
  exact dp (Δ := X × X × X × X × X × X × Δ) (f := fun z : X × X × X × X × X × X × Δ => (z.1,z.2.1,z.2.2.1,z.2.2.2.1)) b h
    ⟨.top,.wk .top,.wk (.wk .top),.wk (.wk (.wk .top))⟩ t

variable {A : Parameters X}

theorem testAt (s : Sets r) (pack : Packet r D.Merge tail bare)
    (hit : Reads r bare i n) (b : Stage D i π) (a : Params A r i d k l)
    (R : X → X → Quad X → X → Prop) :
    Test D A bare R i p ↔ R Q.base Q.graph (n,l,k,d) p := by
  constructor
  · rintro ⟨u,v,d',k',l',n',e,f,w,x,y,z,h⟩
    rwa [(b.base u).mp e,(b.order v).mp f,(a.sizes _).mp w,(a.keys _).mp x,
      (a.allowed _).mp y,pack.single s z hit] at h
  exact fun h => ⟨_,_,_,_,_,_,(b.base _).mpr rfl,(b.order _).mpr rfl,
    (a.sizes _).mpr rfl,(a.keys _).mpr rfl,(a.allowed _).mpr rfl,hit,h⟩

def GoodGate (D : Network P) (A : Parameters X) (tail bare g : X) :=
  ∀ {Q : Poset r} {π : Projection P.order Q.order} {i d k l n : X},
    r i tail → Stage D i π → Params A r i d k l → Reads r bare i n →
      Stage (D.withGate g) i π ∧
      ∀ {H : Q.Cond → Prop} (C : Q.Context H),
        (D.withGate g).On H i ↔ Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval n)

theorem buildGate (s : Sets r) (A : Parameters X) (pack : Packet r D.Merge tail bare) :
    ∃ g, GoodGate D A tail bare g := by
  obtain ⟨R,dp,o,v⟩ := conditionFormula r
  obtain ⟨g,w⟩ := Network.setGate s D tail (testFormula D A bare dp)
  refine ⟨g,?_⟩
  intro Q π i d k l n hi b a hit
  have e (p : Q.Cond) : Reads r g i p.val ↔ R Q.base Q.graph (n,l,k,d) p.val := by
    rw [w,and_iff_right hi,and_iff_right ((b.member _).mpr p.property)]
    exact testAt s pack hit b a R
  constructor
  · refine ⟨b.base,b.order,b.cut,?_⟩
    intro p q m t
    exact (e q).mpr (o Q s.rows s.sep _ m ((e p).mp t))
  intro H C
  apply Iff.trans _ (v C (n,l,k,d)).symm
  exact ⟨fun ⟨p,m,h⟩ => ⟨p,m,(e p).mp h⟩,fun ⟨p,m,h⟩ => ⟨p,m,(e p).mpr h⟩⟩

#print axioms buildGate
end LTF.CHOICE.Lift
