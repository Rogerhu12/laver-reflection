import LTF.CHOICE.LiftRuleOrder

/-! A single pure recursion computes all carrier and order graphs for
a given schedule of parameters. The interpretation clauses below
are independent of the schedule's length. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {A : Parameters X} {levels tail direct : X}

structure Prescribed (D : Policy P) (A : Parameters X) (levels tail direct : X) : Prop where
  stages : D.tail = tail
  limits : D.direct = direct
  hereditary : Hereditary D
  label : ∀ {f i n d k l t : X} {Q : Poset r},
    Reports r f i Q → Params A r i d k l → (∀ x, Reads r levels i x ↔ x = t) →
    (D.names f i n ↔ Ladder.Level r t Q.base n ∧
      ∀ {H : Q.Cond → Prop} (C : Q.Context H), Condition C.mem (C.eval d) (C.eval k)
        (C.eval l) (C.eval n))
  order : ∀ {f i x y : X} {Q : Poset r} {p : Q.Cond},
    Reports r f i Q → Stock.Trim r i x p.val →
    (∀ a b, Reads r x i a → Reads r x i b → a = b) →
    (D.compare f i x y ↔ Stock.Extends Q p i x y)

theorem prescribe (S : Sets r) (w : Rich r) (P : Poset r)
    (A : Parameters X) (levels tail direct : X) :
    ∃ D : Policy P, Prescribed D A levels tail direct := by
  obtain ⟨R,d,h⟩ := (conditionFormula r).atTop S w
  obtain ⟨T,b,k⟩ := (Stock.subsetFormula r).relative S w
  obtain ⟨e,g⟩ := S.sep (fun z => z ≠ z) (.neg (.eq .root .root)) tail
  have empty (z : X) (m : r z e) : False := ((g z).mp m).2 rfl
  have size (f : X) : ∃ u, ∀ i n, r i tail → TestName r A levels R f i n → r n u := by
    obtain ⟨u,a⟩ := namesBound (A := A) (levels := levels) (R := R) S f
    exact ⟨u,fun i n _ t => a i n t⟩
  let D : Policy P := ⟨tail,direct,TestName r A levels R,TestOrder r e T,
    nameFormula A levels d,orderFormula e b,fun l => namesCongr l,fun l => orderCongr l,size⟩
  refine ⟨D,rfl,rfl,?_,?_,?_⟩
  · intro f g k x y u v l m cx cy e
    exact inherited S l m cx cy e
  · intro f i n d' k' l t Q o a s
    constructor
    · rintro ⟨u,v,dd,kk,ll,tt,m,r',y,z,w',j,q⟩
      obtain ⟨rfl,rfl⟩ := o.same m
      rw [(a.sizes _).mp r',(a.keys _).mp y,(a.allowed _).mp z] at q
      rw [(s _).mp w'] at j
      exact ⟨j,(h Q (n,l,k',d')).mp q⟩
    rintro ⟨j,q⟩
    exact ⟨_,_,_,_,_,_,o.get S,(a.sizes _).mpr rfl,(a.keys _).mpr rfl,
      (a.allowed _).mpr rfl,(s _).mpr rfl,j,(h Q (n,l,k',d')).mpr q⟩
  intro f i x y Q p o a one
  constructor
  · rintro ⟨u,v,t,m,j,l,q,z⟩ H C hp n s b' c
    obtain ⟨rfl,rfl⟩ := o.same j
    rw [l.unique S a] at z
    exact (q.member C empty one b').mp ((k Q (n,m) p).mp (z n s) C hp b' c)
  intro l
  obtain ⟨m,q⟩ := Stock.defaultExists r e x i
  refine ⟨_,_,_,m,o.get S,a,q,?_⟩
  intro n s
  apply (k Q (n,m) p).mpr
  intro H C hp b' c
  exact (q.member C empty one b').mpr (l C hp n s b' c)

theorem prepare (S : Base r) (w : Rich r) (P : Poset r)
    (A : Parameters X) (levels tail direct t : X) :
    ∃ (D : Policy P) (f a b : X), Prescribed D A levels tail direct ∧
      Run D f t ∧ D.Result t f a b := by
  obtain ⟨D,h⟩ := prescribe S.toSets w P A levels tail direct
  obtain ⟨f,k⟩ := run D S t
  obtain ⟨a,b,l⟩ := D.existsResult S.toSets t f
  exact ⟨D,f,a,b,h,k,l⟩

#print axioms prepare
end LTF.CHOICE.Lift.Iteration
