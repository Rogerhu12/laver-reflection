import LTF.RULES.MultiArchiveCandidate

/-! One internally finite collection of heads at a common degree is
added to one archive. The premise supplies their actual body readings
in the starting archive; it is not inferred from an unrelated local
completion. All strictly lower-degree Boolean readings are preserved. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r archive middle out root e cut request : M}

def AgreesBelow (h r archive out : M) :=
  ∀ c f, RankBoolean.Hull r c →
    (Read h out c f ↔ Read h archive c f)

theorem agreesBelowDefined (h r : M) : Definable₂ (AgreesBelow h r) := by
  unfold Definable₂ AgreesBelow
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₁ (RankBoolean.defined r) (dt_var 1)
  exact dp_iff
    (app₄ (R := fun archive c f (_ : M) => Read h archive c f) (readUniform h) (dt_var 3) (dt_var 1) (dt_var 0) (dt_const (num 0)))
    (app₄ (R := fun archive c f (_ : M) => Read h archive c f) (readUniform h) (dt_var 2) (dt_var 1) (dt_var 0) (dt_const (num 0)))

theorem AgreesBelow.refl (h r archive : M) : AgreesBelow h r archive archive :=
  fun _ _ _ => Iff.rfl

theorem AgreesBelow.trans (first : AgreesBelow h r archive middle)
    (second : AgreesBelow h r middle out) : AgreesBelow h r archive out :=
  fun c f member => (second c f member).trans (first c f member)

theorem Update.agreesBelow (update : Update archive r root e out)
    (formed : WF root) (degree : Degree root r) : AgreesBelow h r archive out := by
  obtain ⟨chosen,origin⟩ := Key.total e root (num 0)
  exact fun _ _ member => update.lowerRead formed degree origin member

def Requests (cut r request : M) :=
  ∀ c e, mark request c e → lt (pair c e) cut ∧
    ∃ j b, WF b ∧ c = atom 4 j b ∧ Degree c r

theorem requestsDefined (cut r : M) : Definable (Requests cut r) := by
  unfold Definable Requests atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem collectHeads (candidate : Candidate h cut archive)
    (requests : Requests cut r request)
    (body : ∀ j b e, mark request (atom 4 j b) e → WF b →
      ∀ z, names h z → ∀ f, Assignment.Change e j z f → Read h archive b f) :
    ∃ out, Candidate h cut out ∧ AgreesBelow h r archive out ∧
      ∀ c e, mark request c e → mark out c e := by
  let P := fun n : M => ∃ out, Candidate h cut out ∧ AgreesBelow h r archive out ∧
    ∀ c e, mark request c e → lt (pair c e) n → mark out c e
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_and
    · exact app₁ (candidateDefined h cut) (dt_var 0)
    apply dp_and
    · exact app₂ (agreesBelowDefined h r) (dt_const archive) (dt_var 0)
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_mark (dt_const request) (dt_var 1) (dt_var 0)
    apply dp_imp
    · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 3)
    exact dp_mark (dt_var 2) (dt_var 1) (dt_var 0)
  have all : P request := by
    apply induction_on request defined
    · exact ⟨archive,candidate,AgreesBelow.refl h r archive,
        fun c e _ small => (not_lt_zero _ small).elim⟩
    · intro n ih
      obtain ⟨current,valid,agree,seen⟩ := ih
      by_cases present : ∃ c e, n = pair c e ∧ mark request c e
      · obtain ⟨c,e,eq,hit⟩ := present
        obtain ⟨small,j,b,formed,rfl,degree⟩ := requests c e hit
        obtain ⟨q,child⟩ := KeyDegree.total b
        have family : RankSlice.Family r b :=
          ⟨formed,q,child,KeyDegree.forallBody formed degree child⟩
        have every : ∀ z, names h z → ∀ f, Assignment.Change e j z f →
            Read h current b f :=
          fun z domain f step =>
            (agree b f (RankBoolean.base family)).mpr (body j b e hit formed z domain f step)
        obtain ⟨next,update,newCandidate⟩ := insert valid formed small degree every
        have nextAgree := update.agreesBelow (h := h) (RawTree.wfAllIntro j formed) degree
        refine ⟨next,newCandidate,agree.trans nextAgree,?_⟩
        intro d f requested low
        rcases lt_succ.mp low with previous | equal
        · obtain ⟨_,x,a,_,_,rank⟩ := requests d f requested
          exact (update d f).mpr
            (.inl ⟨seen d f requested previous,r,rank,le_refl r⟩)
        · obtain ⟨sameCode,sameEnv⟩ := pair_inj (equal.trans eq)
          subst d f
          exact (update (atom 4 j b) e).mpr (.inr ⟨rfl,rfl⟩)
      · refine ⟨current,valid,agree,?_⟩
        intro c e hit low
        rcases lt_succ.mp low with previous | equal
        · exact seen c e hit previous
        · exact (present ⟨c,e,equal.symm,hit⟩).elim
  obtain ⟨out,valid,agree,seen⟩ := all
  exact ⟨out,valid,agree,fun c e hit => seen c e hit (Names.bit_lt hit)⟩

/-- The returned reading serves every request simultaneously and
preserves every lower Boolean consequence at every assignment. -/
theorem collectReads (candidate : Candidate h cut archive)
    (requests : Requests cut r request)
    (body : ∀ j b e, mark request (atom 4 j b) e → WF b →
      ∀ z, names h z → ∀ f, Assignment.Change e j z f → Read h archive b f) :
    ∃ out, Candidate h cut out ∧ AgreesBelow h r archive out ∧
      ∀ c e, mark request c e → Read h out c e := by
  obtain ⟨out,valid,agree,contains⟩ := collectHeads candidate requests body
  exact ⟨out,valid,agree,fun c e hit => archived valid (contains c e hit)⟩

#print axioms agreesBelowDefined
#print axioms collectHeads
#print axioms collectReads
end LTF.RULES.MultiArchive
