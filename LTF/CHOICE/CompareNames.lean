import LTF.CHOICE.Scope
import LTF.CHOICE.LocalRelation

/-! A condition relates names if a ground set records matching of
their active entries after dense strengthening, in both directions.
The code itself need not be transitive or closed under strengthening. -/
namespace LTF.CHOICE.Poset
open G
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop} (P : Poset r)

def Below (q p : X) := r q P.base ∧ Reads r P.graph q p

def Active (x p a : X) :=
  ∃ s, r s P.base ∧ Reads r x a s ∧ Reads r P.graph p s

def Match (R : X → X → X → Prop) (p x y : X) :=
  ∀ q, P.Below q p → ∀ a, P.Active x q a →
    ∃ u b, P.Below u q ∧ P.Active y u b ∧ R u a b

def Bisim (R : X → X → X → Prop) (p x y : X) :=
  P.Match R p x y ∧ P.Match R p y x

def Certificate (c : X) :=
  ∀ p x y, Cell r c p x y → P.Bisim (Cell r c) p x y

def Equates (p x y : X) := ∃ c, P.Certificate c ∧ Cell r c p x y

theorem pureBelow {q p : Γ → X} (hq : SlotVar id q) (hp : SlotVar id p) :
    TypedPure r id (fun e => P.Below (q e) (p e)) :=
  .both (.mem hq (.param P.base)) (TypedPure.reads (.param P.graph) hq hp)

theorem pureActive : Formula₃ r P.Active := by
  intro Δ instScope x p a hx hp ha
  unfold Active
  apply TypedPure.ex
  exact .both (.mem .top (.param P.base))
    (.both (TypedPure.reads (.wk hx) (.wk ha) .top) (TypedPure.reads (.param P.graph) (.wk hp) .top))

theorem pureMatch {c p x y : Γ → X} (hc : SlotVar id c) (hp : SlotVar id p)
    (hx : SlotVar id x) (hy : SlotVar id y) :
    TypedPure r id (fun e => P.Match (Cell r (c e)) (p e) (x e) (y e)) := by
  unfold Match
  apply TypedPure.all
  apply TypedPure.imp (P.pureBelow .top (.wk hp))
  apply TypedPure.all
  apply TypedPure.imp (P.pureActive (.wk (.wk hx)) (.wk .top) .top)
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (P.pureBelow (.wk .top) (.wk (.wk (.wk .top))))
    (.both (P.pureActive (.wk (.wk (.wk (.wk hy)))) (.wk .top) .top)
      (pureCell (.wk (.wk (.wk (.wk hc)))) (.wk .top) (.wk (.wk .top)) .top))

theorem pureCertificate {c : Γ → X} (hc : SlotVar id c) :
    TypedPure r id (fun e => P.Certificate (c e)) := by
  unfold Certificate Bisim
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  have v := SlotVar.wk (SlotVar.wk (SlotVar.wk hc))
  exact .imp (pureCell v (.wk (.wk .top)) (.wk .top) .top)
    (.both (P.pureMatch v (.wk (.wk .top)) (.wk .top) .top)
      (P.pureMatch v (.wk (.wk .top)) .top (.wk .top)))

theorem pureEquates : Formula₃ r P.Equates := by
  intro Δ instScope p x y hp hx hy
  unfold Equates
  apply TypedPure.ex
  exact .both (P.pureCertificate .top) (pureCell .top (.wk hp) (.wk hx) (.wk hy))

variable {P} {p q x y z a : X} {R T : X → X → X → Prop}

theorem Below.trans (b : P.Below q p) (l : P.Below p x) (h : r x P.base) :
    P.Below q x := ⟨b.1,P.trans b.1 l.1 h b.2 l.2⟩

theorem Active.mono (a : P.Active x p z) (h : r p P.base) (b : P.Below q p) :
    P.Active x q z := by
  obtain ⟨s,k,t,l⟩ := a
  exact ⟨s,k,t,P.trans b.1 h k b.2 l⟩

theorem Active.bound {t : X} (a : P.Active x p z) (cl : Closed r t) (m : r x t) :
    r z t := by
  obtain ⟨_,_,e,_⟩ := a
  exact closedSubname cl m e

theorem Match.map (m : P.Match R p x y)
    (f : ∀ u a b, r u P.base → R u a b → T u a b) : P.Match T p x y := by
  intro t l a h
  obtain ⟨u,b,k,v,e⟩ := m t l a h
  exact ⟨u,b,k,v,f _ _ _ k.1 e⟩

theorem Equates.matches (e : P.Equates p x y) : P.Bisim P.Equates p x y := by
  obtain ⟨c,h,a⟩ := e
  obtain ⟨v,w⟩ := h _ _ _ a
  exact ⟨v.map (fun _ _ _ _ d => ⟨c,h,d⟩),w.map (fun _ _ _ _ d => ⟨c,h,d⟩)⟩

theorem coinduct (rows : Rows r) (sep : CutsFor r)
    (defn : Formula₃ r R) (post : ∀ u a b, r u P.base → R u a b → P.Bisim R u a b)
    (hp : r p P.base) (v : R p x y) : P.Equates p x y := by
  obtain ⟨t,hx,hy,cl⟩ := rows.common x y
  obtain ⟨c,k⟩ := localRelation rows sep defn P.base t
  have narrow {u a b : X} (aa : r a t) (bb : r b t) (m : P.Match R u a b) :
      P.Match (Cell r c) u a b := by
    intro w l s h
    obtain ⟨j,f,e,g,i⟩ := m w l s h
    exact ⟨j,f,e,g,(k _ _ _).mpr ⟨e.1,h.bound cl aa,g.bound cl bb,i⟩⟩
  refine ⟨c,?_,(k _ _ _).mpr ⟨hp,hx,hy,v⟩⟩
  intro u a b h
  obtain ⟨l,i,j,e⟩ := (k u a b).mp h
  obtain ⟨m,n⟩ := post _ _ _ l e
  exact ⟨narrow i j m,narrow j i n⟩

#print axioms coinduct
end LTF.CHOICE.Poset
