import LTF.HUGE.Collapse.Enumeration
import LTF.HUGE.Collapse.Strong
import LTF.CHOICE.TapeRank

/-! Every stage of rank below the last cardinal is small. The union
step uses boundedness of the sets of indices of a proposed injection,
so no product formula for infinite cardinals is needed. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {A B P : X}

theorem Small.byInjection (p : Small r t B) (Z : Kit r)
    (m : MapsTo r f A B) (inj : Injects r f) : Small r t A := by
  rintro ⟨g,n,u⟩
  let R := fun i y => ∃ j, Reads r g i j ∧ Reads r f j y
  have d : D2 r R := by
    intro Γ sc i y h v
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par g) (.wk h) .top) (.reads (par f) .top (.wk v))
  have all : ∀ i, r i t → ∃ y, r y B ∧ R i y := by
    intro i l
    obtain ⟨j,e,mj⟩ := read n l
    obtain ⟨y,s,my⟩ := read m mj
    exact ⟨y,my,j,e,s⟩
  obtain ⟨q,mq,w⟩ := Z.select t B d all
  refine p ⟨q,mq,?_⟩
  intro i j y h l
  obtain ⟨x,a,b⟩ := w i y h
  obtain ⟨z,c,d⟩ := w j y l
  have e := inj _ _ _ b d
  subst z
  exact u _ _ _ a c

theorem Strong.power (p : Strong r t) (Z : Kit r) (e : Enumerated r t A)
    (s : ∀ x, r x P → Sub r x A) : Small r t P := by
  obtain ⟨a,g,l,m,o⟩ := e
  rintro ⟨f,n,inj⟩
  have d : D2 r (Reads r f) := fun i y => .reads (par f) i y
  apply p.pigeon Z l m.2.1 d
  · intro i h
    obtain ⟨y,w,_⟩ := read n h
    exact ⟨y,w⟩
  intro i _ j _ y z fy fz h
  have eq : y = z := by
    apply Z.ext
    intro x
    constructor
    · intro u
      obtain ⟨b,t,v⟩ := o x (s y (value n fy) x u)
      exact (h b t x v).mp u
    intro u
    obtain ⟨b,t,v⟩ := o x (s z (value n fz) x u)
    exact (h b t x v).mpr u
  subst z
  exact inj i j y fy fz

theorem Small.bounded (p : Small r t A) (Z : Kit r) (ord : Ordinal r t)
    (ne : ∃ w, r w t) (reg : Regular r t) (u : Sub r A t) :
    ∃ b, r b t ∧ Sub r A b := by
  obtain ⟨a,f,l,m,o⟩ := p.enumerate Z ord ne
  have n : MapsTo r f a t := ⟨m.1,m.2.1,fun _ _ e => u _ (value m e)⟩
  obtain ⟨b,s,v⟩ := reg a l f n
  refine ⟨b,s,?_⟩
  intro y w
  obtain ⟨i,_,e⟩ := o y w
  exact v i y e

theorem Regular.noCover (p : Regular r t) (Z : Kit r) (ord : Ordinal r t) (l : r a t)
    {R : X → X → Prop} (d : D2 r R)
    (bounds : ∀ i, r i a → ∃ b, r b t ∧ ∀ j, r j t → R i j → r j b)
    (cover : ∀ j, r j t → ∃ i, r i a ∧ R i j) : False := by
  let Q := fun i b => ∀ j, r j t → R i j → r j b
  have q : D2 r Q := by
    intro Γ sc i b u v
    unfold Q
    apply TypedPure.all
    exact .imp (.mem .top (par t)) (.imp (d (.wk u) .top) (.mem .top (.wk v)))
  obtain ⟨f,m,h⟩ := Z.select a t q bounds
  obtain ⟨c,s,e⟩ := p a l f m
  obtain ⟨i,l',u⟩ := cover c s
  obtain ⟨b,n,_⟩ := read m l'
  exact Z.ir c ((ord.down s).1 b (e i b n) c (h i b n c s u))

theorem Small.preimage (p : Small r t B) (Z : Kit r) (m : MapsTo r f t A)
    (inj : Injects r f) (j : ∀ i, r i P ↔ r i t ∧ ∃ y, Reads r f i y ∧ r y B) :
    Small r t P := by
  have d : D2 r (Reads r f) := fun i y => .reads (par f) i y
  obtain ⟨g,n,l⟩ := Z.select P B d (by
    intro i h
    obtain ⟨y,e,s⟩ := ((j i).mp h).2
    exact ⟨y,s,e⟩)
  exact p.byInjection Z n (fun i k y u v => inj i k y (l i y u) (l k y v))

theorem Good.stages (p : Good r t) (Z : Kit r) (ord : Ordinal r t) :
    ∀ a, r a t → Small r t (Z.B.stage a) := by
  let Q := fun a => ∀ A, Z.B.stage a = A → Small r t A
  have q : D1 r Q := by
    intro Γ sc a v
    unfold Q
    apply TypedPure.all
    exact .imp (Z.B.stageDef (.wk v) .top) (smallDef (par t) .top)
  suffices ∀ a, r a t → Q a from fun a l => this a l _ rfl
  apply Z.inductionOn t q
  rintro a l ih _ rfl ⟨f,m,inj⟩
  let R := fun i j => ∃ A y, Z.B.stage i = A ∧ Reads r f j y ∧ Sub r y A
  have d : D2 r R := by
    intro Γ sc i j u v
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (Z.B.stageDef (.wk (.wk u)) (.wk .top))
      (.both (.reads (par f) (.wk (.wk v)) .top) (pSub .top (.wk .top)))
  apply p.1.noCover Z ord l d
  · intro i e
    have it := ord.1 a l i e
    have enum := (ih i e it _ rfl).enumerate Z ord ⟨a,l⟩
    obtain ⟨B,b⟩ := Z.power (Z.B.stage i)
    have small := p.2.power Z enum (fun x => (b x).mp)
    obtain ⟨P,j⟩ := Z.cut t (d.left i)
    have pre : Small r t P := by
      apply small.preimage Z m inj
      intro u
      rw [j]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨_,y,rfl,v,g⟩
        exact ⟨y,v,(b y).mpr g⟩
      rintro ⟨y,v,g⟩
      exact ⟨_,y,rfl,v,(b y).mp g⟩
    obtain ⟨c,h,s⟩ := pre.bounded Z ord ⟨a,l⟩ p.1 (fun u m => ((j u).mp m).1)
    exact ⟨c,h,fun u v g => s u ((j u).mpr ⟨v,g⟩)⟩
  intro j h
  obtain ⟨y,e,u⟩ := read m h
  obtain ⟨i,g,s⟩ := (Z.B.stageFormula a y).mp u
  exact ⟨i,g,_,y,rfl,e,s⟩

#print axioms Good.stages
end LTF.HUGE.Standard.Collapse
