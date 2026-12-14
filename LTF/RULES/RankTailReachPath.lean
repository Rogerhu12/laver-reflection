import LTF.RULES.RankTailReach

/-! Every point in the internally constructed dependency closure has
an internally coded finite path from the seed.  The list is read
backwards: its first entry is the queried descendant, and its last
entry is a seed point.  Every edge is the actual permitted update
recorded by Dependency.Edge; no external natural-number unfolding
or well-foundedness of the model is used. -/
namespace LTF.RULES.RankTail.Dependency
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
        Edge h b p s previous current

theorem pathDefined (h b p s seed reached : M) :
    Definable (Path h b p s seed reached) := by
  unfold Definable Path
  repeat' first
    | apply app₂ (edgeDefined h b p s)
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
    (edge : Edge h b p s parent child)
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

/-- Reachability cannot introduce a formula larger than every seed
formula.  This is an internal Horn invariant; the seed is not
assumed to be itself a mask. -/
theorem Codes.seedAncestor (code : Codes h b p s seed reached)
    (hit : bit reached (pair c e)) :
    ∃ root rootEnv, bit seed (pair root rootEnv) ∧ le c root := by
  let P := fun point : M => ∀ a f, point = pair a f →
    ∃ root rootEnv, bit seed (pair root rootEnv) ∧ le a root
  have defined : Definable P := by
    unfold Definable P le
    repeat' first
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have inherited : P (pair c e) := by
    apply InternalHorn.invariant defined (member := (code (pair c e)).mp hit)
    · intro point small selected a f equal
      refine ⟨a,f,?_,.inr rfl⟩
      exact equal ▸ selected
    · intro left right point small rule first second
      obtain ⟨parent,equal,edge⟩ := rule
      have same : left = parent := (pair_inj equal).1
      have previous : P parent := same ▸ first
      obtain ⟨i,body,degree,env,x,updated,d,parentAt,pointAt,
        rank,request,next,marked,member,lower⟩ := edge
      obtain ⟨root,rootEnv,selected,above⟩ :=
        previous (atom 4 i body) env parentAt
      intro a f pointIs
      have sameCode : a = d := (pair_inj (pointIs.symm.trans pointAt)).1
      subst a
      exact ⟨root,rootEnv,selected,
        .inl (lt_of_lt_of_le
          (lt_of_le_of_lt (lt_succ.mp lower) (Choice.rightSmall 4 i body)) above)⟩
  exact inherited c e rfl

theorem Codes.formulaBound {bound : M} (code : Codes h b p s seed reached)
    (initial : ∀ a f, bit seed (pair a f) → lt a bound)
    (hit : bit reached (pair c e)) : lt c bound := by
  obtain ⟨root,rootEnv,selected,below⟩ := code.seedAncestor hit
  exact lt_of_le_of_lt below (initial root rootEnv selected)

/-- A nontrivial step in the actual finite path strictly lowers both
formula measures, even though its environment can have grown. -/
theorem Edge.descends {a f r : M}
    (edge : Edge h b p s (pair a e) (pair c f))
    (rank : KeyDegree.Degree a r) :
    lt c a ∧ ∃ degree, KeyDegree.Degree c degree ∧ lt degree r :=
  ⟨edge.codeDrop,(edge.rankDrop rank).2⟩

#print axioms Codes.path
#print axioms Codes.seedAncestor
#print axioms Codes.formulaBound
#print axioms Edge.descends
end LTF.RULES.RankTail.Dependency
