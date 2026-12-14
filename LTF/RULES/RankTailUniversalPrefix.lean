import LTF.RULES.RankTailQuantifierFree
import LTF.RULES.RankTailActualHead

/-! A response-to-certificate cut for arbitrary internal positive
universal prefixes over quantifier-free matrices. The finite visit
code and the induction both live in the PA model. No standard
natural-number bound on the number of universal binders is used.

The construction introduces no negative universal certificate and
does not replace the selector with an arbitrary counterexample. -/
namespace LTF.RULES.RankTail.UniversalPrefix
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h ceiling seedP seedS k old c a b i e r nodes other : M}
variable {F : M → M → Prop}

def Rule (nodes c : M) :=
  QuantifierFree.Form c ∨
    ∃ i body, c = atom 4 i body ∧ mark nodes body (num 0)

def Closed (nodes : M) := ∀ c, mark nodes c (num 0) → Rule nodes c

def Form (c : M) := ∃ nodes, mark nodes c (num 0) ∧ Closed nodes

theorem defined : Definable (Form (M := M)) := by
  unfold Definable Form Closed Rule atom
  repeat' first
    | apply app₁ QuantifierFree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Rule.mono (row : Rule nodes c)
    (keep : ∀ d, mark nodes d (num 0) → mark other d (num 0)) :
    Rule other c := by
  rcases row with qf | ⟨i,body,shape,child⟩
  · exact .inl qf
  · exact .inr ⟨i,body,shape,keep body child⟩

theorem record (closed : Closed nodes) (row : Rule nodes c) : Form c := by
  obtain ⟨one,singleton⟩ := Diagonal.singleton c (num 0)
  obtain ⟨out,joined⟩ := Join.combine nodes one
  have keep : ∀ d, mark nodes d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inl hit)
  refine ⟨out,(joined c (num 0)).mpr
    (.inr ((singleton c (num 0)).mpr ⟨rfl,rfl⟩)),?_⟩
  intro d hit
  rcases (joined d (num 0)).mp hit with before | added
  · exact (closed d before).mono keep
  · obtain ⟨rfl,_⟩ := (singleton d (num 0)).mp added
    exact row.mono keep

theorem ofQuantifierFree (member : QuantifierFree.Form c) : Form c :=
  record (nodes := num 0)
    (fun _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim) (.inl member)

theorem universal (i : M) (member : Form c) : Form (atom 4 i c) := by
  obtain ⟨nodes,hit,closed⟩ := member
  exact record closed (.inr ⟨i,c,rfl,hit⟩)

theorem view (member : Form c) :
    QuantifierFree.Form c ∨ ∃ i body, c = atom 4 i body ∧ Form body := by
  obtain ⟨nodes,hit,closed⟩ := member
  rcases closed c hit with qf | ⟨i,body,shape,child⟩
  · exact .inl qf
  · exact .inr ⟨i,body,shape,nodes,child,closed⟩

theorem formed (member : Form c) : WF c := by
  let P := fun d : M => Form d → WF d
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (app₁ NormImages.wfDefined (dt_var 0))
  suffices P c from this member
  apply strong_induction_on c dp
  intro d ih member
  rcases view member with qf | ⟨i,body,rfl,child⟩
  · exact QuantifierFree.formed qf
  · exact RawTree.wfAllIntro i (ih body (Choice.rightSmall 4 i body) child)

private def Certified (h i body env degree : M) :=
  ∃ p, RankedLive h (S degree) p (num 0) ∧
    mark p (atom 4 i body) env ∧
    LocalForces p (num 0) (atom 4 i body) env True

private theorem certifiedDefined (h : M) :
    Definable₄ (Certified h (M := M)) := by
  unfold Definable₄ Certified
  apply dp_ex
  apply dp_and
  · exact app₄ (R := fun r p s (_ : M) => RankedLive h r p s)
      (rankedUniform h) (dt_add (dt_var 4) (dt_const (num 1)))
      (dt_var 0) (dt_const (num 0)) (dt_const (num 0))
  · apply dp_and
    · unfold atom
      exact dp_mark (dt_var 0)
        (dt_pair (dt_const (num 4))
          (dt_pair (dt_var 1) (dt_pair (dt_var 2) (dt_const (num 0)))))
        (dt_var 3)
    · unfold atom
      exact localTrueDef (dt_var 0) (dt_const (num 0))
        (dt_pair (dt_const (num 4))
          (dt_pair (dt_var 1) (dt_pair (dt_var 2) (dt_const (num 0)))))
        (dt_var 3)

/-- Every response retains the same family and history. In the
universal step, checked self and bound-variable erasure supply all
inner responses. The actual inner certificate is strictly below the
outer parent, so genLower applies with no rank-elimination premise. -/
theorem respondsParent
    (familyDefined : Definable₂ F)
    (actual : ∀ bound table, F bound table →
      AtomicResponses.Family h ceiling seedP seedS bound table)
    (stable : ExtendibleTables.Extendible F k old)
    (member : Form a)
    (rank : Degree (atom 4 i a) r)
    (typed : Assignment.Admissible (names h) e)
    (response : RelativeResponses.Responds F h k old i a e) :
    ∃ p, RankedLive h (S r) p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True := by
  let P := fun body : M => Form body → ∀ binder env degree,
    Degree (atom 4 binder body) degree →
    Assignment.Admissible (names h) env →
    RelativeResponses.Responds F h k old binder body env →
    Certified h binder body env degree
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact app₁ defined (dt_var 0)
    · apply dp_all
      apply dp_all
      apply dp_all
      apply dp_imp
      · unfold atom
        exact app₂ KeyDegree.defined
          (dt_pair (dt_const (num 4))
            (dt_pair (dt_var 2) (dt_pair (dt_var 3) (dt_const (num 0)))))
          (dt_var 0)
      · apply dp_imp
        · exact SelfInner.admittedDef (dt_const h) (dt_var 1)
        · exact dp_imp
            (app₃ (RelativeResponses.responseUniform familyDefined h k old)
              (dt_var 2) (dt_var 3) (dt_var 1))
            (app₄ (certifiedDefined h) (dt_var 2) (dt_var 3)
              (dt_var 1) (dt_var 0))
  suffices P a from this member i e r rank typed response
  apply strong_induction_on a dp
  intro body ih member binder env degree rank typed response
  rcases view member with qf | ⟨inner,tail,shape,child⟩
  · exact QuantifierFree.respondsParent actual stable response qf rank typed
  · subst body
    obtain ⟨innerDegree,innerRank⟩ := KeyDegree.total (atom 4 inner tail)
    have lower : le (S innerDegree) degree :=
      succ_le_of_lt (KeyDegree.forallBody (RawTree.wfAllIntro inner (formed child))
        rank innerRank)
    have good (value : M) (domain : names h value)
        (updated : M) (next : Next env binder value updated) (challenge : M) :
        ∃ p s, Mask h challenge p s ∧ RankPersistent.Closed degree p s ∧
          LocalForces p s (atom 4 inner tail) updated True := by
      have admitted := Assignment.preserves typed domain next.1
      have innerResponse := RelativeResponses.Responds.ofHead actual
        (response value updated domain next) (formed child) admitted
      obtain ⟨p,source,_,forced⟩ :=
        ih tail (Choice.rightSmall 4 inner tail) child
          inner updated innerDegree innerRank admitted innerResponse
      obtain ⟨u,v,mask,keep,closed⟩ := source challenge
      exact ⟨u,v,mask,fun c f hit => (closed c f hit).mono lower,forced.mono keep⟩
    obtain ⟨p,_,marked,forced,ranked⟩ :=
      genLower (RawTree.wfAllIntro inner (formed child)) rank good
    exact ⟨p,ranked,marked,forced⟩

/-- Fresh distribution now supplies a genuine lower target source
for an arbitrary internal universal prefix, rather than only a
quantifier-free right body. The guard remains unrestricted. -/
theorem distributionParent
    (familyDefined : Definable₂ F)
    (actual : ∀ bound table, F bound table →
      AtomicResponses.Family h ceiling seedP seedS bound table)
    (stable : ExtendibleTables.Extendible F k old)
    (parent : mark seedP (atom 4 i (atom 3 a b)) e)
    (major : Degree (atom 4 i (atom 3 a b)) r) (room : le r ceiling)
    (wa : WF a) (absent : Absent i a) (member : Form b)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair a e) k) (condition : mark old a e) :
    ∃ p, RankedLive h r p (num 0) ∧ mark p (atom 4 i b) e := by
  have parentResponse : RelativeResponses.Responds F h k old i (atom 3 a b) e := by
    intro value updated domain next
    obtain ⟨bound,ready⟩ :=
      AtomicResponses.parentRespondsBelow
        (h := h) (r := ceiling) (seedP := seedP) (seedS := seedS)
        (k := k) (t := old) parent major room typed value updated domain next
    exact ⟨bound,fun cut table large good matching =>
      ready cut table large (actual cut table good) matching⟩
  have response := RelativeResponses.Responds.drop actual parentResponse
    wa absent typed point condition
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨p,ranked,marked,_⟩ :=
    respondsParent familyDefined actual stable member rank typed response
  have lower : le (S q) r := succ_le_of_lt (DistRank.targetBelow major rank)
  refine ⟨p,?_,marked⟩
  intro challenge
  obtain ⟨u,v,mask,keep,closed⟩ := ranked challenge
  exact ⟨u,v,mask,keep,fun c f hit => (closed c f hit).mono lower⟩

#print axioms defined
#print axioms universal
#print axioms formed
#print axioms respondsParent
#print axioms distributionParent
end LTF.RULES.RankTail.UniversalPrefix
