import LTF.CHOICE.CollapsePath

/-! Deterministic paths agree on common indices, by separation
of the first disagreement in the internal ordinal. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r R : X → X → Prop} {f g d K i x y : X}

def Determinate (R : X → X → Prop) := ∀ t x y, R t x → R t y → x = y

theorem pathPure {Γ : Type} {u : Γ → X} (dp : Formula r R) (d K : X) (v : Var id u) :
    Pure r id (fun z => Path r R d K (u z)) := by
  unfold Path Follows
  apply Pure.both
  · apply Pure.all
    apply Pure.imp (.mem .top (.wk v))
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.param d)) (.both (.mem .top (.param K))
      (Pure.op (.wk .top) .top (.wk (.wk .top))))
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.all
    exact .imp (Pure.reads (.wk (.wk (.wk v))) (.wk (.wk .top)) (.wk .top))
      (.imp (Pure.reads (.wk (.wk (.wk v))) (.wk (.wk .top)) .top) (.eq (.wk .top) .top))
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.imp (Pure.reads (.wk (.wk v)) (.wk .top) .top)
    apply Pure.all
    apply Pure.imp (.mem .top (.wk (.wk .top)))
    apply Pure.ex
    exact Pure.reads (.wk (.wk (.wk (.wk v)))) (.wk .top) .top
  apply Pure.all
  apply Pure.all
  apply Pure.imp (Pure.reads (.wk (.wk v)) (.wk .top) .top)
  apply Pure.ex
  exact .both (historyPure (.wk (.wk (.wk v))) (.wk (.wk .top)) .top) (dp .top (.wk .top))

theorem Path.agree (p : Path r R d K f) (q : Path r R d K g)
    (S : Sets r) (ord : Ordinal r d) (one : Determinate R)
    (e : Reads r f i x) (h : Reads r g i y) : x = y := by
  let A := fun i => ∃ x y, Reads r f i x ∧ Reads r g i y ∧ ¬ x = y
  have dp : Pure r id A := by
    unfold A
    apply Pure.ex
    apply Pure.ex
    exact .both (Pure.reads (.param f) (.wk (.wk .root)) (.wk .top))
      (.both (Pure.reads (.param g) (.wk (.wk .root)) .top) (.neg (.eq (.wk .top) .top)))
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,_,⟨a,b,ea,eb,ne⟩,first⟩ :=
    S.least dp ord.1 ⟨i,(p.typed e).1,x,y,e,h,bad⟩
  have same (j) (m : r j k) (z) : Reads r f j z ↔ Reads r g j z := by
    constructor
    · intro t
      obtain ⟨w,l⟩ := q.2.2.1 k b eb j m
      have eq : z = w := Classical.byContradiction (fun n => first j m ⟨z,w,t,l,n⟩)
      exact eq.symm ▸ l
    intro t
    obtain ⟨w,l⟩ := p.2.2.1 k a ea j m
    have eq : w = z := Classical.byContradiction (fun n => first j m ⟨w,z,l,t,n⟩)
    exact eq ▸ l
  obtain ⟨t,ht,ra⟩ := p.2.2.2 k a ea
  obtain ⟨u,hu,rb⟩ := q.2.2.2 k b eb
  have eq := S.ext t u (fun z => (ht.change same z).trans (hu z).symm)
  subst u
  exact ne (one t a b ra rb)

theorem Sets.longest (S : Sets r) (ord : Ordinal r d) (dp : Formula r R)
    (one : Determinate R) (K : X) :
    ∃ u, Path r R d K u ∧ ∀ f, Path r R d K f → ∀ p, r p f → r p u := by
  obtain ⟨t,md,mk,cl⟩ := S.rows.common d K
  obtain ⟨box,cover⟩ := S.rows.box t
  let A := fun p => ∃ f, Path r R d K f ∧ r p f
  have da : Pure r id A := by
    unfold A
    apply Pure.ex
    exact .both (pathPure dp d K .top) (.mem (.wk .root) .top)
  obtain ⟨u,h⟩ := S.sep A da box
  have incl (f) (p : Path r R d K f) (z) (m : r z f) : r z u := by
    obtain ⟨i,x,mi,mx,op⟩ := p.1 z m
    obtain ⟨w,mw,q⟩ := cover i x (cl d md i mi) (cl K mk x mx)
    exact (h z).mpr ⟨S.pairEq q op ▸ mw,f,p,m⟩
  have read (i x) : Reads r u i x ↔ ∃ f, Path r R d K f ∧ Reads r f i x := by
    constructor
    · rintro ⟨z,m,op⟩
      obtain ⟨f,p,l⟩ := ((h z).mp m).2
      exact ⟨f,p,z,l,op⟩
    rintro ⟨f,p,z,m,op⟩
    exact ⟨z,incl f p z m,op⟩
  have unique (i x y) (e : Reads r u i x) (l : Reads r u i y) : x = y := by
    obtain ⟨f,p,s⟩ := (read i x).mp e
    obtain ⟨g,q,v⟩ := (read i y).mp l
    exact p.agree q S ord one s v
  refine ⟨u,⟨?_,unique,?_,?_⟩,incl⟩
  · intro z m
    obtain ⟨f,p,l⟩ := ((h z).mp m).2
    exact p.1 z l
  · intro i x e j m
    obtain ⟨f,p,s⟩ := (read i x).mp e
    obtain ⟨y,l⟩ := p.2.2.1 i x s j m
    exact ⟨y,(read j y).mpr ⟨f,p,l⟩⟩
  intro i x e
  obtain ⟨f,p,s⟩ := (read i x).mp e
  obtain ⟨v,w,ok⟩ := p.2.2.2 i x s
  refine ⟨v,w.change ?_,ok⟩
  intro j m y
  refine ⟨fun l => (read j y).mpr ⟨f,p,l⟩,?_⟩
  intro ey
  obtain ⟨z,l⟩ := p.2.2.1 i x s j m
  exact unique j z y ((read j z).mpr ⟨f,p,l⟩) ey ▸ l

#print axioms Sets.longest
end LTF.CHOICE.Collapse
