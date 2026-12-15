import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseBranch
import LTF.CHOICE.Ground

/-! Simultaneous decisions from internal DC and closure.  The
next requirement may depend on the entire previous history. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {d f p : X} {P : LTF.CHOICE.Poset r}

def Lower (P : LTF.CHOICE.Poset r) (f p : X) :=
  ∀ i x, Reads r f i x → Reads r P.graph p x

def Descending (P : LTF.CHOICE.Poset r) (f : X) :=
  ∀ i j x y, r i j → Reads r f i x → Reads r f j y → Reads r P.graph y x

def ClosedThrough (P : LTF.CHOICE.Poset r) (d : X) :=
  ∀ i, (r i d ∨ i = d) → ∀ f, MapsTo r f i P.base → Descending P f →
    ∃ p, r p P.base ∧ Lower P f p

def Move (P : LTF.CHOICE.Poset r) (p : X) (R : X → X → Prop) (t x : X) :=
  Reads r P.graph x p ∧ Lower P t x ∧ R t x

theorem moveFormula (P : LTF.CHOICE.Poset r) (p : X) (dp : Formula r R) :
    Formula r (Move P p R) := by
  intro Γ instScope t x ht hx
  unfold Move Lower
  apply TypedPure.both (TypedPure.reads (.param P.graph) hx (.param p))
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.wk (.wk ht)) (.wk .top) .top)
      (TypedPure.reads (.param P.graph) (.wk (.wk hx)) .top)
  exact dp ht hx

theorem moveDescending (rows : Rows r) (q : Solution r d P.base (Move P p R) f) :
    Descending P f := by
  intro i j x y l e h
  obtain ⟨t,hist,ok⟩ := q.2 j y h
  exact ok.2.1 i x ((hist.read rows).mpr ⟨l,e⟩)

theorem ClosedThrough.below (cl : ClosedThrough P d) (rows : Rows r)
    (mp : r p P.base) {i : X} (lo : r i d ∨ i = d)
    (q : Solution r i P.base (Move P p R) f) :
    ∃ x, r x P.base ∧ Reads r P.graph x p ∧ Lower P f x := by
  by_cases ne : ∃ j, r j i
  · obtain ⟨j,mj⟩ := ne
    obtain ⟨y,e,_⟩ := q.1.2.1 j mj
    obtain ⟨_,_,yp,_,_⟩ := q.2 j y e
    obtain ⟨x,mx,h⟩ := cl i lo f q.1 (moveDescending rows q)
    exact ⟨x,mx,P.trans mx (q.1.2.2 j y e) mp (h j y e) yp,h⟩
  exact ⟨p,mp,P.refl p mp,fun j _ e => (ne ⟨j,inDomain q.1 e⟩).elim⟩

theorem DC.fuse (dc : DC r d) (S : Sets r) (ord : Ordinal r d)
    (cl : ClosedThrough P d) (mp : r p P.base) (dp : Formula r R)
    (step : ∀ i, r i d → ∀ t, Solution r i P.base (Move P p R) t →
      ∀ x, r x P.base → Reads r P.graph x p → Lower P t x →
        ∃ y, r y P.base ∧ Reads r P.graph y x ∧ R t y) :
    ∃ f x, Solution r d P.base (Move P p R) f ∧
      r x P.base ∧ Reads r P.graph x p ∧ Lower P f x := by
  have nextMove : ∀ i, r i d → ∀ t, Solution r i P.base (Move P p R) t →
      ∃ y, r y P.base ∧ Move P p R t y := by
    intro i mi t h
    obtain ⟨x,mx,xp,low⟩ := cl.below S.rows mp (.inl mi) h
    obtain ⟨y,my,yx,e⟩ := step i mi t h x mx xp low
    exact ⟨y,my,P.trans my mx mp yx xp,
      fun j z rj => P.trans my mx (h.1.2.2 j z rj) yx (low j z rj),e⟩
  obtain ⟨f,h⟩ := dc.branch S ord (moveFormula P p dp) ⟨p,mp⟩ nextMove
  obtain ⟨x,mx,xp,l⟩ := cl.below S.rows mp (.inr rfl) h
  exact ⟨f,x,h,mx,xp,l⟩

#print axioms DC.fuse
end LTF.CHOICE.Collapse
