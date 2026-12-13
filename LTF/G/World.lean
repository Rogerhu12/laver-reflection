import LTF.G.Bisim

namespace LTF.G
variable {α : Type} {r : α → α → Prop}

namespace Level

def eqv (L : Level r) : Setoid {x // W r x} where
  r x y := Sim r x.val y.val
  iseqv := ⟨fun _ => L.refl _, fun h => L.sym h, fun h k => L.trans h k⟩

def World (L : Level r) := Quotient L.eqv
def cls (L : Level r) (x : α) (h : W r x) : L.World := Quotient.mk L.eqv ⟨x,h⟩

variable (L : Level r)
theorem rep (X : L.World) : ∃ x, ∃ h : W r x, L.cls x h = X := by
  refine Quotient.inductionOn X ?_
  exact fun a => ⟨a.val,a.property,rfl⟩

theorem eq_cls {x y : α} {hx : W r x} {hy : W r y} :
    L.cls x hx = L.cls y hy ↔ Sim r x y :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

def mem (X : L.World) (Y : L.World) : Prop :=
  Quotient.lift (fun a : {x // W r x} =>
    ∃ u, ∃ h : W r u, r u a.val ∧ L.cls u h = X)
    (by
      intro a b e
      have m := Sim.matching (r := r) (x := a.val) (y := b.val) e
      apply propext
      constructor
      · rintro ⟨u,hu,p,q⟩
        obtain ⟨v,t,k⟩ := m.1 u p
        exact ⟨v,b.property.down t L.toRows,t, (L.eq_cls.mpr (L.sym k)).trans q⟩
      · rintro ⟨v,hv,p,q⟩
        obtain ⟨u,t,k⟩ := m.2 v p
        exact ⟨u,a.property.down t L.toRows,t, (L.eq_cls.mpr k).trans q⟩) Y

theorem mem_cls {X : L.World} {y : α} {hy : W r y} :
    L.mem X (L.cls y hy) ↔ ∃ u, ∃ h : W r u, r u y ∧ L.cls u h = X :=
  Iff.rfl

theorem edge {x y : α} {hx : W r x} {hy : W r y} (e : r x y) :
    L.mem (L.cls x hx) (L.cls y hy) := L.mem_cls.mpr ⟨x,hx,e,rfl⟩

theorem extensional {X Y : L.World} (h : ∀ Z, L.mem Z X ↔ L.mem Z Y) : X = Y := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  apply L.eq_cls.mpr
  apply (L.sim_iff x y).mpr
  constructor
  · intro u e
    obtain ⟨v,hv,t,k⟩ := L.mem_cls.mp ((h (L.cls u (hx.down e L.toRows))).mp (L.edge e))
    exact ⟨v,t,L.sym (L.eq_cls.mp k)⟩
  · intro v e
    obtain ⟨u,hu,t,k⟩ := L.mem_cls.mp ((h (L.cls v (hy.down e L.toRows))).mpr (L.edge e))
    exact ⟨u,t,L.eq_cls.mp k⟩

def Pull (P : L.World → Prop) (x : α) := ∃ h : W r x, P (L.cls x h)

theorem separate {P : L.World → Prop} (cut : Slice r (L.Pull P)) (X : L.World) :
    Row L.mem (fun Z => L.mem Z X ∧ P Z) := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy⟩ := cut x
  have wy : W r y := W.up (fun u e => hx.down ((hy u).mp e).1 L.toRows)
  refine ⟨L.cls y wy, fun Z => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp h
    obtain ⟨e,_,p⟩ := (hy u).mp t
    exact ⟨L.edge e,p⟩
  · rintro ⟨h,p⟩
    obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp h
    exact L.edge ((hy u).mpr ⟨t,hu,p⟩)

theorem foundation (X : L.World) (cut : Slice r (L.Pull (fun z => L.mem z X)))
    (ne : ∃ Z, L.mem Z X) :
    ∃ Y, L.mem Y X ∧ ∀ Z, L.mem Z Y → ¬ L.mem Z X := by
  obtain ⟨Z,e⟩ := ne
  obtain ⟨z,hz,rfl⟩ := L.rep Z
  obtain ⟨y,⟨hy,p⟩,m⟩ := L.minimum cut hz ⟨hz,e⟩
  refine ⟨L.cls y hy,p,?_⟩
  intro U u v
  obtain ⟨a,ha,t,rfl⟩ := L.mem_cls.mp u
  exact m a t ⟨ha,v⟩

theorem pairing (X Y : L.World) : ∃ Z, Double L.mem X Y Z := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy,rfl⟩ := L.rep Y
  obtain ⟨p,hp⟩ := L.two x y
  have wp : W r p := by
    apply W.up
    intro u e
    rcases (hp u).mp e with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  refine ⟨L.cls p wp, fun Z => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨u,hu,t,rfl⟩ := L.mem_cls.mp e
    rcases (hp u).mp t with h | h
    · subst u
      exact .inl rfl
    · subst u
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact L.edge ((hp x).mpr (.inl rfl))
    · exact L.edge ((hp y).mpr (.inr rfl))

theorem unionRow (raw : ∀ x, Row r (fun u => ∃ v, r v x ∧ r u v)) (X : L.World) :
    Row L.mem (fun U => ∃ V, L.mem V X ∧ L.mem U V) := by
  obtain ⟨x,hx,rfl⟩ := L.rep X
  obtain ⟨y,hy⟩ := raw x
  have wy : W r y := by
    apply W.up
    intro u e
    obtain ⟨v,t,p⟩ := (hy u).mp e
    exact (hx.down t L.toRows).down p L.toRows
  refine ⟨L.cls y wy, fun U => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨u,hu,e,rfl⟩ := L.mem_cls.mp h
    obtain ⟨v,t,p⟩ := (hy u).mp e
    exact ⟨L.cls v (hx.down t L.toRows),L.edge t,L.edge p⟩
  · rintro ⟨V,e,d⟩
    obtain ⟨v,hv,t,rfl⟩ := L.mem_cls.mp e
    obtain ⟨u,hu,p,rfl⟩ := L.mem_cls.mp d
    exact L.edge ((hy u).mpr ⟨v,t,p⟩)

#check extensional
#check separate
#print axioms extensional
#print axioms foundation
#print axioms unionRow
end Level
end LTF.G
