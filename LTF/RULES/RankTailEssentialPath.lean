import LTF.RULES.RankTailEssentialClosure

/-! Every point in the internally constructed dependency closure has
an internally coded finite path from the seed.  The list is read
backwards: its first entry is the queried descendant, and its last
entry is a seed point.  Every edge is the actual permitted update
recorded by EssentialGraph.Step; no external natural-number unfolding
or well-foundedness of the model is used. -/
namespace LTF.RULES.RankTail.EssentialGraph
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed reached parent child c e : M}

def Path (h b p s seed reached point : M) :=
  bit reached point ∧
    ∃ length trace root,
      Lookup trace (num 0) point ∧ Lookup trace length root ∧
      bit seed root ∧ bit reached root ∧
      ∀ j, lt j length → ∃ previous current,
        Lookup trace j current ∧ Lookup trace (S j) previous ∧
        bit reached current ∧ bit reached previous ∧
        Step h b p s previous current

theorem pathDefined (h b p s seed reached : M) :
    Definable (Path h b p s seed reached) := by
  unfold Definable Path
  repeat' first
    | apply app₂ (stepDefined h b p s)
    | apply Assignment.dpLookup
    | apply dp_bit
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Path.singleton (selected : bit seed child) (kept : bit reached child) :
    Path h b p s seed reached child := by
  refine ⟨kept,num 0,pair child (num 0),child,
    Assignment.first _ _,Assignment.first _ _,selected,kept,?_⟩
  intro j impossible
  exact (not_lt_zero j impossible).elim

theorem Path.extend (code : Codes h b p s seed reached)
    (edge : Step h b p s parent child)
    (path : Path h b p s seed reached parent) :
    Path h b p s seed reached child := by
  obtain ⟨kept,length,trace,root,first,last,selected,retained,steps⟩ := path
  have childKept := code.fire edge kept
  refine ⟨childKept,S length,pair child trace,root,
    Assignment.first _ _,(Assignment.tail child trace length root).mpr last,
    selected,retained,?_⟩
  intro j small
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · exact ⟨parent,child,Assignment.first _ _,
      (Assignment.tail child trace (num 0) parent).mpr first,
      childKept,kept,edge⟩
  · have lower : lt j length := by
      rcases lt_succ.mp (lt_trans (lt_succ_self j) small) with low | equal
      · exact low
      · subst j
        exact (lt_irrefl _ small).elim
    obtain ⟨previous,current,currentAt,previousAt,currentKept,previousKept,step⟩ :=
      steps j lower
    exact ⟨previous,current,(Assignment.tail child trace j current).mpr currentAt,
      (Assignment.tail child trace (S j) previous).mpr previousAt,
      currentKept,previousKept,step⟩

theorem Codes.path (code : Codes h b p s seed reached)
    (hit : bit reached child) : Path h b p s seed reached child := by
  apply InternalHorn.invariant (pathDefined h b p s seed reached)
    (member := (code child).mp hit)
  · intro point small selected
    exact Path.singleton selected
      ((code point).mpr (InternalHorn.fromSeed small selected))
  · intro left right point small rule first second
    obtain ⟨parent,equal,edge⟩ := rule
    have same : left = parent := (pair_inj equal).1
    exact Path.extend code edge (same ▸ first)


theorem Step.codeDrop {a f : M} (edge : Step h b p s parent child)
    (parentPoint : Point parent a f) (childPoint : Point child c e) : lt c a := by
  obtain ⟨u,v,d,g,i,body,degree,sourceEnv,x,z,
    childAt,needed,failed,included⟩ := edge.unpack
  have parentAt : Point parent (atom 4 i body) sourceEnv :=
    (failed.original included).elim (fun yes => .inl yes.1) (fun no => .inr no.1)
  have sameChild : c = d := (pointUnique childPoint childAt).1
  have sameParent : a = atom 4 i body := (pointUnique parentPoint parentAt).1
  subst c
  subst a
  exact lt_of_le_of_lt (lt_succ.mp needed.2.1) (Choice.rightSmall 4 i body)

/-- The path starts at an actual original signed seed assertion.
Every step retains the same original mask, its exact erased sign,
the permitted update, and the failed parent-body force. -/
theorem traced {seedP seedS oldP oldS : M}
    (minimal : MinimalMask.Minimal h b seedP seedS oldP oldS p s)
    (marked : Marked p s child) :
    ∃ length trace root,
      Lookup trace (num 0) child ∧ Lookup trace length root ∧
      Marked seedP seedS root ∧
      ∀ j, lt j length → ∃ parent child,
        Lookup trace j child ∧ Lookup trace (S j) parent ∧
        Marked p s parent ∧ Marked p s child ∧ Step h b p s parent child := by
  obtain ⟨seed,reached,roots,code,matching⟩ := complete minimal
  obtain ⟨kept,length,trace,root,first,last,selected,retained,steps⟩ :=
    code.path ((matching child).mpr marked)
  refine ⟨length,trace,root,first,last,(roots root).mp selected,?_⟩
  intro j small
  obtain ⟨parent,child,currentAt,previousAt,currentKept,previousKept,edge⟩ :=
    steps j small
  exact ⟨parent,child,currentAt,previousAt,
    (matching parent).mp previousKept,(matching child).mp currentKept,edge⟩

#print axioms Codes.path
#print axioms Step.codeDrop
#print axioms traced
end LTF.RULES.RankTail.EssentialGraph
