import LTF.CHOICE.Ground

/-! Coding a bounded ternary relation by a set of ordered pairs. Neither
the bound nor the code is assumed to be an outside well-founded set. -/
namespace LTF.CHOICE
open G
variable {X Γ : Type} {r : X → X → Prop}

def Formula₃ (r : X → X → Prop) (R : X → X → X → Prop) :=
  ∀ {Γ : Type} {p x y : Γ → X}, Var id p → Var id x → Var id y →
    Pure r id (fun e => R (p e) (x e) (y e))

def Cell (r : X → X → Prop) (c p x y : X) :=
  ∃ k, Reads r c p k ∧ OP r x y k

theorem pureCell {c p x y : Γ → X} (a : Var id c) (b : Var id p)
    (d : Var id x) (e : Var id y) :
    Pure r id (fun z => Cell r (c z) (p z) (x z) (y z)) := by
  unfold Cell
  apply Pure.ex
  exact .both (Pure.reads (.wk a) (.wk b) .top) (Pure.op (.wk d) (.wk e) .top)

private def Block (r : X → X → Prop) (R : X → X → X → Prop) (d t box p k : X) :=
  r p d ∧ r k box ∧ ∃ x y, r x t ∧ r y t ∧ R p x y ∧ OP r x y k

private theorem blockScan {R : X → X → X → Prop} (h : Formula₃ r R) (d t box : X) :
    Pure r id (Scan r (Block r R d t box)) := by
  unfold Scan Block
  apply Pure.ex
  apply Pure.ex
  apply Pure.both
  · apply Pure.both (.mem (.wk .top) (.param d))
    apply Pure.both (.mem .top (.param box))
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.param t)) (.both (.mem .top (.param t))
      (.both (h (.wk (.wk (.wk .top))) (.wk .top) .top)
        (Pure.op (.wk .top) .top (.wk (.wk .top)))))
  exact Pure.op (.wk .top) .top (.wk (.wk .root))

theorem localRelation (h : Rows r) (sep : Comprehension r)
    {R : X → X → X → Prop} (f : Formula₃ r R) (d t : X) :
    ∃ c, ∀ p x y, Cell r c p x y ↔ r p d ∧ r x t ∧ r y t ∧ R p x y := by
  obtain ⟨box,cover⟩ := h.box t
  obtain ⟨b,hd,hb,cl⟩ := h.common d box
  obtain ⟨c,k⟩ := h.encode b (R := Block r R d t box)
    (fun _ _ w => ⟨cl d hd _ w.1,cl box hb _ w.2.1⟩) (sep _ (blockScan f d t box))
  refine ⟨c,?_⟩
  intro p x y
  constructor
  · rintro ⟨q,a,l⟩
    obtain ⟨m,_,u,v,ux,vy,s,b'⟩ := (k p q).mp a
    obtain ⟨rfl,rfl⟩ := op_unique b' l
    exact ⟨m,ux,vy,s⟩
  rintro ⟨m,i,j,v⟩
  obtain ⟨q,a,b'⟩ := cover x y i j
  exact ⟨q,(k p q).mpr ⟨m,a,x,y,i,j,v,b'⟩,b'⟩

theorem closedSubname {t x a s : X} (cl : Closed r t) (h : r x t)
    (e : Reads r x a s) : r a t := by
  obtain ⟨p,px,u,v,b,_,k⟩ := e
  exact cl _ (cl _ (cl _ h _ px) _ ((k u).mpr (.inl rfl))) _ ((b a).mpr (.inl rfl))

#print axioms localRelation
end LTF.CHOICE
