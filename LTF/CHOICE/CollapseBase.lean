import LTF.CHOICE.Scope
import LTF.G.Ranks
import LTF.G.Predicates

/-! All sequences and partial functions below are sets in the model.
The only comprehension used to form a graph is for a pure predicate. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b d f x y z : X}

structure Sets (r : X → X → Prop) : Prop where
  rows : Rows r
  sep : CutsFor r
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a
  union : ∀ a, Row r (fun x => ∃ t, r t a ∧ r x t)
  power : ∀ a, Row r (fun t => ∀ x, r x t → r x a)

def Formula (r : X → X → Prop) (P : X → X → Prop) :=
  ∀ {Γ : Type} [Scope X Γ] {u v : Γ → X}, SlotVar id u → SlotVar id v → TypedPure r id (fun e => P (u e) (v e))

def Injects (r : X → X → Prop) (f a b : X) :=
  MapsTo r f a b ∧ ∀ x y z, Reads r f x z → Reads r f y z → x = y

theorem inDomain (h : MapsTo r f a b) (e : Reads r f x y) : r x a := by
  obtain ⟨p,hp,op⟩ := e
  obtain ⟨v,w,hv,other⟩ := h.1 p hp
  exact (op_unique op other).1.symm ▸ hv

theorem single (h : MapsTo r f a b) (e : Reads r f x y) (q : Reads r f x z) : y = z := by
  obtain ⟨_,_,uniq⟩ := h.2.1 _ (inDomain h e)
  exact (uniq _ e).trans (uniq _ q).symm

namespace Sets
variable (S : Sets r)
include S

theorem least {P : X → Prop} (dp : TypedPure r id P) (c : Closed r d)
    (given : ∃ x, r x d ∧ P x) : ∃ x, r x d ∧ P x ∧ ∀ y, r y x → ¬ P y := by
  obtain ⟨t,h⟩ := S.sep _ dp d
  obtain ⟨x,hx,g⟩ := given
  obtain ⟨v,m,k⟩ := S.foundation t ⟨x,(h x).mpr ⟨hx,g⟩⟩
  obtain ⟨hv,l⟩ := (h v).mp m
  exact ⟨v,hv,l,fun y e p => k y e ((h y).mpr ⟨c v hv y e,p⟩)⟩

theorem irrefl (x : X) : ¬ r x x := by
  obtain ⟨t,h⟩ := S.rows.two x x
  obtain ⟨y,m,p⟩ := S.foundation t ⟨x,(h x).mpr (.inl rfl)⟩
  have e := ((h y).mp m).elim id id
  subst y
  exact fun g => p x g m

theorem pairEq {p q : X} (hp : OP r x y p) (hq : OP r x y q) : p = q := by
  obtain ⟨u,v,lu,lv,k⟩ := hp
  obtain ⟨i,j,li,lj,l⟩ := hq
  have e := S.ext u i (fun z => (lu z).trans (li z).symm)
  have m := S.ext v j (fun z => (lv z).trans (lj z).symm)
  subst i j
  exact S.ext p q (fun z => (k z).trans (l z).symm)

theorem pack {P : X → X → Prop} (dp : Formula r P) (a b : X) :
    ∃ f, (∀ p, r p f → ∃ i x, r i a ∧ OP r i x p) ∧
      ∀ i x, Reads r f i x ↔ r i a ∧ r x b ∧ P i x := by
  obtain ⟨t,ma,mb,cl⟩ := S.rows.common a b
  obtain ⟨box,cover⟩ := S.rows.box t
  let T := fun p => ∃ i x, r i a ∧ r x b ∧ P i x ∧ OP r i x p
  have pureT : TypedPure r id T := by
    unfold T
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param a)) (.both (.mem .top (.param b))
      (.both (dp (.wk .top) .top) (TypedPure.op (.wk .top) .top (.wk (.wk .root)))))
  obtain ⟨f,h⟩ := S.sep T pureT box
  refine ⟨f,?_,?_⟩
  · intro p m
    obtain ⟨i,x,mi,_,_,op⟩ := ((h p).mp m).2
    exact ⟨i,x,mi,op⟩
  intro i x
  constructor
  · rintro ⟨p,m,op⟩
    obtain ⟨j,y,mj,my,k,q⟩ := ((h p).mp m).2
    obtain ⟨rfl,rfl⟩ := op_unique op q
    exact ⟨mj,my,k⟩
  rintro ⟨mi,mx,k⟩
  obtain ⟨p,m,op⟩ := cover i x (cl _ ma _ mi) (cl _ mb _ mx)
  exact ⟨p,(h p).mpr ⟨m,i,x,mi,mx,k,op⟩,op⟩

theorem collect {P : X → X → Prop} (dp : Formula r P)
    (total : ∀ i, r i a → ∃ y, r y b ∧ P i y)
    (unique : ∀ i, r i a → ∀ x y, r x b → r y b → P i x → P i y → x = y) :
    ∃ f, MapsTo r f a b ∧ ∀ i x, Reads r f i x ↔ r i a ∧ r x b ∧ P i x := by
  obtain ⟨f,pairs,read⟩ := S.pack dp a b
  refine ⟨f,⟨pairs,?_,fun i x h => ((read i x).mp h).2.1⟩,read⟩
  intro i hi
  obtain ⟨y,my,p⟩ := total i hi
  refine ⟨y,(read i y).mpr ⟨hi,my,p⟩,?_⟩
  intro z e
  obtain ⟨_,mz,q⟩ := (read i z).mp e
  exact unique i hi z y mz my q p

end Sets
#print axioms Sets.collect
end LTF.CHOICE.Collapse
