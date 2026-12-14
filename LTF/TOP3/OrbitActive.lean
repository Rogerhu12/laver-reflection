import LTF.TOP3.OrbitValid
import LTF.TOP3.EnvFinite

/-! A test at rank r only reads the first r + 1 coordinates. Its
addresses therefore include partially unsaturated rows. Requiring
the top H to be unsaturated would lose the rejection witnesses. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j x y u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {C D : M → M}

def Active (L : Series T h H l) (P : Slots T h M) (r i j x : M) :=
  le i l ∧ Row T h j ∧ lt (T.action j (L.col i r)) s ∧
    P.ok (T.action j (L.col i (num 0))) x

theorem Active.front (f : Active L P r i j x) (b : le r H) :
    Front s h r (image T j (L.col i)) :=
  ((L.front _ f.1).cut b).map f.2.2.1

theorem Active.cut (f : Active L P r i j x) (b : le r H) (a : le u r) :
    Active L P u i j x := ⟨f.1,f.2.1,(f.front b).bound a,f.2.2.2⟩

theorem Active.move (f : Active L P r i j x) (b : le r H) {q k : M}
    (hq : Row T h q) (m : lt (T.action q (image T j (L.col i) r)) s)
    (act : Compose T q j k) : Active L P r i k (P.push q x) := by
  refine ⟨f.1,act.row hq f.2.1,by rw [act.action]; exact m,?_⟩
  rw [act.action]
  exact P.valid f.2.2.2 hq (((f.front b).map m).bound (zero_le _))

theorem addr_inj {k q : M} (a : addr i j x = addr k q y) : i = k ∧ j = q ∧ x = y :=
  ⟨(pair_inj a).1,pair_inj (pair_inj a).2⟩

def Admits (L : Series T h H l) (P : Slots T h M) (r a : M) :=
  ∃ i j x, a = addr i j x ∧ Active L P r i j x

def Span (P : Slots T h M) (r x : M) (C : M → M) (y : M) (D : M → M) :=
  ∃ q, Row T h q ∧ P.push q x = y ∧
    (∀ k, lt k r → T.action q (C k) = D k) ∧ le (T.action q (C r)) (D r)

theorem Span.refl (f : Front s h r C) (ok : P.ok (C (num 0)) x) : Span P r x C x C :=
  ⟨num 0,Row.zero T f.base,P.unit ok,fun _ b =>
    T.atZero (le_of_lt (f.bound (le_of_lt b))),.inr (T.atZero (le_of_lt f.top))⟩

theorem Span.push {p : M} (a : Span P r x C y D) (f : Front s h r C)
    (ok : P.ok (C (num 0)) x) (hp : Row T h p) (k : lt (T.action p (D r)) s) :
    Span P r x C (P.push p y) (image T p D) := by
  obtain ⟨q,hq,rfl,eq,b⟩ := a
  obtain ⟨z,g⟩ := compose T p q
  have l : le (T.action z (C r)) (image T p D r) := by
    rw [g.action]
    exact T.act_mono b
  have sm := lt_of_le_of_lt l k
  refine ⟨z,g.row hp hq,(P.mul ok hp hq g ((f.map sm).bound (zero_le _))).symm,?_,l⟩
  intro i hi
  rw [g.action,eq i hi]
  rfl

theorem Span.raise {Z : M → M} (a : Span P r x C y D) (same : ∀ i, lt i r → D i = Z i)
    (k : le (D r) (Z r)) : Span P r x C y Z := by
  obtain ⟨q,hq,w,e,g⟩ := a
  exact ⟨q,hq,w,fun i hi => (e i hi).trans (same i hi),le_trans g k⟩

theorem Span.pass (a : Span P r x C y D) (f : Front s h r C)
    (g : Front s h r D) (ok : P.ok (C (num 0)) x)
    (A : Prefix P r) (h : A.holds x C) : A.holds y D := by
  obtain ⟨q,hq,rfl,eq,b⟩ := a
  have k := lt_of_le_of_lt b g.top
  exact A.raise (f.map k) g (P.valid ok hq ((f.map k).bound (zero_le _)))
    eq b (A.move f ok hq k h)

def Reach (L : Series T h H l) (P : Slots T h M) (r a b : M) :=
  ∃ i j x k q y, a = addr i j x ∧ b = addr k q y ∧ Active L P r i j x ∧
    Active L P r k q y ∧ Span P r x (image T j (L.col i)) y (image T q (L.col k))

def Closed (L : Series T h H l) (P : Slots T h M) (r : M) (u : M → Prop) :=
  ∀ a b, Reach L P r a b → u a → u b

def Rep (L : Series T h H l) (A : Prefix P r) (u : M → Prop) :=
  ∀ {i j x}, Active L P r i j x → (u (addr i j x) ↔ A.holds x (image T j (L.col i)))

variable {U V : M → Prop} {A : Prefix P r}

theorem Rep.closed (d : Rep L A U) (hr : le r H) : Closed L P r U := by
  rintro _ _ ⟨i,j,x,k,q,y,rfl,rfl,f,g,reach⟩ hit
  exact (d g).mpr (reach.pass (f.front hr) (g.front hr) f.2.2.2 A ((d f).mp hit))

def hull (L : Series T h H l) (P : Slots T h M) (hr : le r H) (u : M → Prop) :
    Prefix P r where
  holds x C := ∃ i j y, Active L P r i j y ∧ u (addr i j y) ∧
    Span P r y (image T j (L.col i)) x C
  move := by
    rintro _ _ _ _ _ hp k ⟨i,j,y,a,v,hit⟩
    exact ⟨i,j,y,a,v,hit.push (a.front hr) a.2.2.2 hp k⟩
  raise := by
    rintro _ _ _ _ _ _ same k ⟨i,j,y,a,v,hit⟩
    exact ⟨i,j,y,a,v,hit.raise same k⟩

theorem Closed.rep (d : Closed L P r U) (hr : le r H) : Rep L (hull L P hr U) U := by
  intro i j x f
  constructor
  · exact fun hit => ⟨_,_,_,f,hit,Span.refl (f.front hr) f.2.2.2⟩
  · rintro ⟨k,q,y,g,hit,reach⟩
    exact d _ _ ⟨_,_,_,_,_,_,rfl,rfl,g,f,reach⟩ hit

#print axioms Rep.closed
#print axioms Closed.rep
end LTF.TOP3.Command
