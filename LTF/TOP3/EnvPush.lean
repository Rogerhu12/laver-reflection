import LTF.TOP3.EnvRead

/-! Pointwise row action on a bounded graph. The graph is defined
also on invalid codes. Totality and preservation of all labels
are asserted only for admissible assignments. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h : M}
  {T : Table s t} {P : Slots T h M}
  {d b e f i j k u v x y z : M}

def Good (P : Slots T h M) (d b u e : M) :=
  Normal d b e ∧
  (∀ i, lt i d → ∃ x, At d b e i x) ∧
  ∀ i x, At d b e i x → P.ok u x ∧ ∀ y, At d b e i y → x = y

theorem Good.ok (a : Good P d b u e) (r : At d b e i x) : P.ok u x :=
  (a.2.2 i x r).1

theorem Good.get (a : Good P d b u e) (l : lt i d) : ∃ x, At d b e i x :=
  a.2.1 _ l

theorem Good.unique (a : Good P d b u e) (r : At d b e i x) (q : At d b e i y) : x = y :=
  (a.2.2 i x r).2 y q

theorem Good.extend (a : Good P d b u e) (l : le u v) (m : lt v s) : Good P d b v e :=
  ⟨a.1,a.2.1,fun i x r => ⟨P.extend (a.ok r) l m,(a.2.2 i x r).2⟩⟩

theorem Good.agree (a : Good P d b u e) (g : Good P d b v f)
    (r : ∀ i x, At d b e i x → At d b f i x) : e = f := by
  apply a.1.unique g.1
  intro i x
  refine ⟨r i x,fun q => ?_⟩
  obtain ⟨y,p⟩ := a.get q.1
  rw [g.unique q (r _ _ p)]
  exact p

theorem goodDef (p : Finite P b) (d : M) : Definable₂ (Good P d b) := by
  unfold Definable₂ Good
  repeat' first
    | apply dpAt
    | apply app₁ (normalDef d b)
    | apply app₂ p.dom
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const

def ImageGraph (P : Slots T h M) (d b j e f : M) :=
  Normal d b f ∧
  ∀ i y, At d b f i y ↔ lt i d ∧ lt y b ∧ ∃ x, At d b e i x ∧ P.push j x = y

theorem imageGraph (p : Finite P b) (d j e : M) : ∃ f, ImageGraph P d b j e f := by
  let R := fun i y => ∃ x, At d b e i x ∧ P.push j x = y
  have q : Definable₂ R := by
    unfold Definable₂ R
    apply dp_ex
    apply dp_and
    · apply dpAt <;> definable
    · apply p.dpPush <;> definable
  obtain ⟨f,w,_,r⟩ := graph q d b
  exact ⟨f,w,r⟩

noncomputable def act (p : Finite P b) (d j e : M) := Classical.choose (imageGraph p d j e)

theorem acts (p : Finite P b) (d j e : M) : ImageGraph P d b j e (act p d j e) :=
  Classical.choose_spec (imageGraph p d j e)

theorem actDef (p : Finite P b) (d : M) :
    Definable₄ (fun j e f (_ : M) => act p d j e = f) := by
  have eq : (fun j e f (_ : M) => act p d j e = f) =
      (fun j e f (_ : M) => ImageGraph P d b j e f) := by
    funext j e f w
    apply propext
    constructor
    · rintro rfl
      exact acts p d j e
    intro g
    have a := acts p d j e
    exact a.1.unique g.1 (fun i y => (a.2 i y).trans (g.2 i y).symm)
  rw [eq]
  unfold Definable₄ ImageGraph
  repeat' first
    | apply dpAt
    | apply app₁ (normalDef d b)
    | apply p.dpPush
    | apply dp_all
    | apply dp_ex
    | apply dp_and
    | apply dp_iff
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem moved (p : Finite P b) (a : Good P d b u e)
    (r : Row T h j) (m : lt (T.action j u) s) (q : At d b e i x) :
    At d b (act p d j e) i (P.push j x) :=
  ((acts p d j e).2 ..).mpr ⟨q.1,p.small (P.valid (a.ok q) r m),x,q,rfl⟩

theorem valid (p : Finite P b) (a : Good P d b u e)
    (r : Row T h j) (m : lt (T.action j u) s) :
    Good P d b (T.action j u) (act p d j e) := by
  have g := acts p d j e
  refine ⟨g.1,?_,?_⟩
  · intro i hi
    obtain ⟨x,q⟩ := a.get hi
    exact ⟨_,moved p a r m q⟩
  intro i x q
  obtain ⟨_,_,v,hv,rfl⟩ := (g.2 i x).mp q
  refine ⟨P.valid (a.ok hv) r m,?_⟩
  intro y z
  obtain ⟨_,_,w,hw,rfl⟩ := (g.2 i y).mp z
  rw [a.unique hv hw]

#print axioms actDef
#print axioms valid
end LTF.TOP3.Command.Env
