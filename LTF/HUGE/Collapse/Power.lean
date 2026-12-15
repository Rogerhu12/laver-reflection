import LTF.HUGE.Collapse.Simultaneous

/-! The ultrapower closure argument at a fixed stage V.
If many coordinates have a missing subset, choose such subsets by one
object graph. The ultrafilter decides membership of each fixed element,
giving a single subset A. Simultaneous agreement on the hull and the
presence of A in the hull contradict the defining property of the graph. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L V A B : X}

def Copies (r : X → X → Prop) (L V x A : X) :=
  ∃ B, Hull r L x B ∧ Sub r B V ∧ ∀ z, Hull r L x z → (r z A ↔ r z B)

def Full (r : X → X → Prop) (L V x : X) :=
  ∀ A, Sub r A V → Copies r L V x A

theorem copiesDef : D3 r (Copies r L) := by
  intro Γ sc V x A u v w
  unfold Copies
  apply TypedPure.ex
  apply TypedPure.both (hullDef (.wk v) .top)
  apply TypedPure.both (pSub .top (.wk u))
  apply TypedPure.all
  exact .imp (hullDef (.wk (.wk v)) .top)
    (.iff' (.mem .top (.wk (.wk w))) (.mem .top (.wk .top)))

theorem fullDef : D2 r (Full r L) := by
  intro Γ sc V x u v
  unfold Full
  apply TypedPure.all
  exact .imp (pSub .top (.wk u)) (copiesDef (.wk u) (.wk v) .top)

variable (S : Seed r I U k t) (C : Catalogue r t L)
include S C

theorem represent (V f : X) :
    ∃ A, Sub r A V ∧ Large r U (fun x => ∀ z, Hull r L x z →
      r z V → (r z A ↔ ∃ y, Reads r f x y ∧ r z y)) := by
  let R := fun z x => ∃ y, Reads r f x y ∧ r z y
  have d : D2 r R := by
    intro Γ sc z x u v
    unfold R
    apply TypedPure.ex
    exact .both (.reads (par f) (.wk v) .top) (.mem (.wk u) .top)
  obtain ⟨A,m,n⟩ := S.decisions V d
  let Q := fun z x => r z V → (r z A ↔ R z x)
  have q : D2 r Q := fun u v =>
    .imp (.mem u (par V)) (.iff' (.mem u (par A)) (d u v))
  refine ⟨A,m,simultaneous S C q ?_⟩
  intro z _
  by_cases h : r z V
  · exact (n z h).mono (fun _ e _ => e)
  exact S.F.every (fun _ _ e => False.elim (h e))

theorem fullAt (i : X) (l : r i t) :
    Large r U (Full r L (C.Z.B.stage i)) := by
  let V := C.Z.B.stage i
  apply S.F.byContradiction (S.Z.cut I (P := Full r L V) (fun x => fullDef (par V) x))
  rintro ⟨d,du,bad⟩
  let R := fun x A => Sub r A V ∧ ¬ Copies r L V x A
  have p : D2 r R := fun u v => .both (pSub v (par V)) (.neg (copiesDef (par V) u v))
  have tot : ∀ x, r x d → ∃ A, R x A := by
    intro x h
    apply Classical.byContradiction
    intro no
    exact bad x h (fun A s => Classical.byContradiction (fun n => no ⟨A,s,n⟩))
  obtain ⟨_,f,m,j⟩ := S.Z.collect d p tot
  obtain ⟨A,a,w⟩ := represent S C V f
  have av : r A (C.Z.B.stage t) := (C.Z.B.stageFormula t A).mpr ⟨i,l,a⟩
  have d' : Large r U (fun x => r x d) := ⟨d,du,fun _ h => h⟩
  obtain ⟨x,_,⟨e,g⟩,b⟩ := ((d'.both (inside S C av) S.F).both w S.F).witness S.F
  obtain ⟨y,fy,_⟩ := read m e
  obtain ⟨s,miss⟩ := j x y fy
  refine miss ⟨A,g,a,?_⟩
  intro z u
  constructor
  · intro zy
    exact (b z u (s z zy)).mpr ⟨y,fy,zy⟩
  intro za
  obtain ⟨v,fv,zv⟩ := (b z u (a z za)).mp za
  exact (unique m fv fy) ▸ zv

theorem allPowers :
    Large r U (fun x => ∀ i, r i x → Full r L (C.Z.B.stage i) x) := by
  let P := fun i x => ∀ V, C.Z.B.stage i = V → Full r L V x
  have p : D2 r P := by
    intro Γ sc i x u v
    unfold P
    apply TypedPure.all
    exact .imp (C.Z.B.stageDef (.wk u) .top) (fullDef .top (.wk v))
  have q : ∀ i, r i t → Large r U (P i) := by
    intro i l
    apply (fullAt S C i l).mono
    rintro _ e _ rfl
    exact e
  exact (S.diag p q).mono (fun _ h i l => h i l _ rfl)

#print axioms fullAt
#print axioms allPowers
end LTF.HUGE.Standard.Collapse
