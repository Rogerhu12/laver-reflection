import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBase

/-! An internal history is a set of pairs, including at a limit
index of a possibly externally ill-founded ordinal. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {f g i j t d K x y : X}

def History (r : X → X → Prop) (f i t : X) :=
  ∀ p, r p t ↔ ∃ j x, r j i ∧ Reads r f j x ∧ OP r j x p

theorem historyPure {Γ : Type} [Scope X Γ] {u v w : Γ → X}
    (hu : SlotVar id u) (hv : SlotVar id v) (hw : SlotVar id w) :
    TypedPure r id (fun z => History r (u z) (v z) (w z)) := by
  unfold History
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hw))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hv))))
    (.both (TypedPure.reads (.wk (.wk (.wk hu))) (.wk .top) .top)
      (TypedPure.op (.wk .top) .top (.wk (.wk .top))))

theorem History.read (h : History r f i t) (rows : Rows r) :
    Reads r t j x ↔ r j i ∧ Reads r f j x := by
  constructor
  · rintro ⟨p,hp,op⟩
    obtain ⟨k,y,m,e,q⟩ := (h p).mp hp
    obtain ⟨rfl,rfl⟩ := op_unique op q
    exact ⟨m,e⟩
  rintro ⟨m,e⟩
  obtain ⟨p,op⟩ := rows.op j x
  exact ⟨p,(h p).mpr ⟨j,x,m,e,op⟩,op⟩

theorem History.change (h : History r f i t)
    (same : ∀ j, r j i → ∀ x, Reads r f j x ↔ Reads r g j x) : History r g i t := by
  intro p
  apply (h p).trans
  constructor
  · rintro ⟨j,x,m,e,q⟩
    exact ⟨j,x,m,(same j m x).mp e,q⟩
  rintro ⟨j,x,m,e,q⟩
  exact ⟨j,x,m,(same j m x).mpr e,q⟩

theorem Sets.history (S : Sets r) (f i : X) : ∃ t, History r f i t := by
  let T := fun p => ∃ j x, r j i ∧ OP r j x p
  have dp : TypedPure r id T := by
    unfold T
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param i)) (TypedPure.op (.wk .top) .top (.wk (.wk .root)))
  obtain ⟨t,h⟩ := S.sep T dp f
  refine ⟨t,?_⟩
  intro p
  apply (h p).trans
  constructor
  · rintro ⟨m,j,x,l,op⟩
    exact ⟨j,x,l,⟨p,m,op⟩,op⟩
  rintro ⟨j,x,l,⟨q,m,oq⟩,op⟩
  exact ⟨S.pairEq oq op ▸ m,j,x,l,op⟩

def Follows (r R : X → X → Prop) (f : X) :=
  ∀ i x, Reads r f i x → ∃ t, History r f i t ∧ R t x

def Path (r R : X → X → Prop) (d K f : X) :=
  (∀ p, r p f → ∃ i x, r i d ∧ r x K ∧ OP r i x p) ∧
  (∀ i x y, Reads r f i x → Reads r f i y → x = y) ∧
  (∀ i x, Reads r f i x → ∀ j, r j i → ∃ y, Reads r f j y) ∧
  Follows r R f

theorem Path.typed (h : Path r R d K f) (e : Reads r f i x) : r i d ∧ r x K := by
  obtain ⟨p,m,q⟩ := e
  obtain ⟨j,y,hj,hy,k⟩ := h.1 p m
  obtain ⟨rfl,rfl⟩ := op_unique q k
  exact ⟨hj,hy⟩

theorem Path.maps (h : Path r R d K f) {b : X}
    (cover : ∀ i, r i b ↔ ∃ x, Reads r f i x) : MapsTo r f b K := by
  refine ⟨?_,?_,fun _ _ e => (h.typed e).2⟩
  · intro p m
    obtain ⟨i,x,_,_,op⟩ := h.1 p m
    exact ⟨i,x,(cover i).mpr ⟨x,p,m,op⟩,op⟩
  intro i hi
  obtain ⟨x,e⟩ := (cover i).mp hi
  exact ⟨x,e,fun y q => h.2.1 i y x q e⟩

theorem History.maps (h : History r f i t) (rows : Rows r)
    (m : MapsTo r f d K) (c : Closed r d) (hi : r i d) : MapsTo r t i K := by
  refine ⟨?_,?_,fun j x e => m.2.2 j x ((h.read rows).mp e).2⟩
  · intro p hp
    obtain ⟨j,x,l,_,q⟩ := (h p).mp hp
    exact ⟨j,x,l,q⟩
  intro j hj
  obtain ⟨x,e,k⟩ := m.2.1 j (c i hi j hj)
  exact ⟨x,(h.read rows).mpr ⟨hj,e⟩,fun y q => k y ((h.read rows).mp q).2⟩

end LTF.CHOICE.Collapse
