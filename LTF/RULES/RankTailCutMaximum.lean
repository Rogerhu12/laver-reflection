import LTF.RULES.RankTailFiniteCut

/-! Highest real major degree in an internally finite row code.
The maximum is selected by PA leastness of strict upper bounds;
the selected degree is witnessed by an actual encoded row. -/
namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {rows head tail env r bound : M}

def Upper (rows bound : M) :=
  ∀ head tail env q, At rows head tail env → Degree head q → lt q bound

theorem upperDefined (rows : M) : Definable (Upper rows) := by
  unfold Definable Upper At
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp
    (dp_bit (dt_const rows) (dt_pair (dt_var 3)
      (dt_pair (dt_var 2) (dt_var 1))))
    (dp_imp (app₂ KeyDegree.defined (dt_var 3) (dt_var 0))
      (dp_lt (dt_var 0) (dt_var 4)))

theorem Valid.headWF (valid : Valid rows) (hit : At rows head tail env) : WF head := by
  obtain ⟨i,a,equal,formed⟩ := (valid head tail env hit).universalHead
  rw [equal]
  exact RawTree.wfAllIntro i formed

theorem headBelowRows (hit : At rows head tail env) : lt head rows :=
  lt_trans (fst_lt_pair head (pair tail env)) (Names.bit_lt hit)

theorem Valid.upper (valid : Valid rows) : Upper rows rows := by
  intro head tail env q hit rank
  exact lt_of_le_of_lt (KeyDegree.nonincrease (valid.headWF hit) rank)
    (headBelowRows hit)

/-- The finite row set itself supplies the initial strict bound.
There is no separately assumed rank bound or standard enumeration. -/
theorem highest (valid : Valid rows)
    (inhabited : ∃ head tail env, At rows head tail env) :
    ∃ r head tail env, At rows head tail env ∧
      Degree head r ∧ AtMost r rows := by
  obtain ⟨bound,upper,least⟩ :=
    Names.least (upperDefined rows) rows valid.upper
  rcases zero_or_succ bound with zero | ⟨r,equal⟩
  · obtain ⟨head,tail,env,hit⟩ := inhabited
    obtain ⟨q,rank⟩ := KeyDegree.total head
    have bad := upper head tail env q hit rank
    rw [zero] at bad
    exact (not_lt_zero q bad).elim
  · subst bound
    have bounded : AtMost r rows := by
      intro head tail env hit
      obtain ⟨q,rank⟩ := KeyDegree.total head
      exact ⟨q,rank,lt_succ.mp (upper head tail env q hit rank)⟩
    have attained : ∃ head tail env, At rows head tail env ∧ Degree head r := by
      apply Classical.byContradiction
      intro missing
      apply least r (lt_succ_self r)
      intro head tail env q hit rank
      rcases lt_succ.mp (upper head tail env q hit rank) with lower | same
      · exact lower
      · exact (missing ⟨head,tail,env,hit,same ▸ rank⟩).elim
    obtain ⟨head,tail,env,hit,rank⟩ := attained
    exact ⟨r,head,tail,env,hit,rank,bounded⟩

#print axioms upperDefined
#print axioms Valid.upper
#print axioms highest
end LTF.RULES.RankTail.FiniteCut
