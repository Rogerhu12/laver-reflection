import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseResolve

/-! A tape of choices records pairs of a condition and a candidate
name. Projection to the first components takes place in the model. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d a U V f p : X}
  {P : LTF.CHOICE.Poset r}

def Project (r : X → X → Prop) (f i q : X) :=
  ∃ z x, Reads r f i z ∧ OP r q x z

theorem projectFormula (r : X → X → Prop) (f : X) : Formula r (Project r f) := by
  intro Γ instScope i q hi hq
  unfold Project
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param f) (.wk (.wk hi)) (.wk .top))
    (TypedPure.op (.wk (.wk hq)) .top (.wk .top))

theorem projected (S : Sets r) (prod : Product r P.base U V) (m : MapsTo r f a V) :
    ∃ g, MapsTo r g a P.base ∧ ∀ i q, Reads r g i q ↔ Project r f i q := by
  have total : ∀ i, r i a → ∃ q, r q P.base ∧ Project r f i q := by
    intro i mi
    obtain ⟨z,e,_⟩ := m.2.1 i mi
    obtain ⟨q,x,mq,_,op⟩ := (prod z).mp (m.2.2 i z e)
    exact ⟨q,mq,z,x,e,op⟩
  have one : ∀ i, r i a → ∀ q t, r q P.base → r t P.base →
      Project r f i q → Project r f i t → q = t := by
    rintro _ _ _ _ _ _ ⟨z,_,e,op⟩ ⟨w,_,h,pair⟩
    rw [single m h e] at pair
    exact (op_unique op pair).1
  obtain ⟨g,n,read⟩ := S.collect (projectFormula r f) total one
  refine ⟨g,n,?_⟩
  intro i q
  apply (read i q).trans
  refine ⟨fun h => h.2.2,?_⟩
  rintro ⟨z,x,e,op⟩
  exact ⟨inDomain m e,(prod.coords (m.2.2 i z e) op).1,z,x,e,op⟩

def Under (P : LTF.CHOICE.Poset r) (f q : X) :=
  ∀ i z t x, Reads r f i z → OP r t x z → Reads r P.graph q t

theorem underFormula (P : LTF.CHOICE.Poset r) : Formula r (Under P) := by
  intro Γ instScope f q hf hq
  unfold Under
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk (.wk (.wk hf)))) (.wk (.wk (.wk .top))) (.wk (.wk .top)))
    (.imp (TypedPure.op (.wk .top) .top (.wk (.wk .top)))
      (TypedPure.reads (.param P.graph) (.wk (.wk (.wk (.wk hq)))) (.wk .top)))

def Record (r : X → X → Prop) (E : X → X → X → Prop) (t z : X) :=
  ∃ q x, OP r q x z ∧ E t q x

def Advance (P : LTF.CHOICE.Poset r) (p : X) (E : X → X → X → Prop) (t q x : X) :=
  Reads r P.graph q p ∧ Under P t q ∧ E t q x

theorem recordFormula {E : X → X → X → Prop} (dp : Relation r E) :
    Formula r (Record r E) := by
  intro Γ instScope t z ht hz
  unfold Record
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.op (.wk .top) .top (.wk (.wk hz)))
    (dp (.wk (.wk ht)) (.wk .top) .top)

theorem advanceFormula (P : LTF.CHOICE.Poset r) (p : X)
    {E : X → X → X → Prop} (dp : Relation r E) : Relation r (Advance P p E) := by
  intro Γ instScope t q x ht hq hx
  exact .both (TypedPure.reads (.param P.graph) hq (.param p))
    (.both (underFormula P ht hq) (dp ht hq hx))

theorem ClosedThrough.record (cl : ClosedThrough P d) (S : Sets r)
    (prod : Product r P.base U V) (ma : r a d ∨ a = d) (mp : r p P.base)
    {E : X → X → X → Prop} (run : Solution r a V (Record r (Advance P p E)) f) :
    ∃ q, r q P.base ∧ Reads r P.graph q p ∧ Under P f q := by
  obtain ⟨g,n,read⟩ := projected S prod run.1
  have desc : Descending P g := by
    intro i j x y l e h
    obtain ⟨z,b,m,op⟩ := (read i x).mp e
    obtain ⟨w,c,k,pair⟩ := (read j y).mp h
    obtain ⟨t,hist,q,_,oq,_,under,_⟩ := run.2 j w k
    rw [(op_unique pair oq).1]
    exact under i z x b ((hist.read S.rows).mpr ⟨l,m⟩) op
  by_cases ne : ∃ i, r i a
  · obtain ⟨i,mi⟩ := ne
    obtain ⟨z,m,_⟩ := run.1.2.1 i mi
    obtain ⟨_,_,t,y,op,tp,_⟩ := run.2 i z m
    obtain ⟨q,mq,h⟩ := cl a ma g n desc
    have e := (read i t).mpr ⟨z,y,m,op⟩
    exact ⟨q,mq,P.trans mq (n.2.2 i t e) mp (h i t e) tp,
      fun j w v x k o => h j v ((read j v).mpr ⟨w,x,k,o⟩)⟩
  exact ⟨p,mp,P.refl p mp,fun i _ _ _ m _ => (ne ⟨i,inDomain run.1 m⟩).elim⟩

#print axioms ClosedThrough.record
end LTF.CHOICE.Collapse
