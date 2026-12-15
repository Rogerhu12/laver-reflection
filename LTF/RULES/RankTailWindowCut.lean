import LTF.RULES.RankTailCutMaximum
import LTF.RULES.RankTailMajorWindow
import LTF.RULES.RankTailQueryWindows
import LTF.RULES.Definable3

/-! Encode the actual three window rule families as one internal
finite cut object. The substituted target and environment are retained
literally. No bound on the hidden substitution-variable index is used. -/
namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h plan limit rows head tail env q r window : M}

def AtWindow (window head tail env : M) :=
  Clause head tail ∧
    (lt (pair (atom 3 head tail) env) window ∨
      ∃ i, head = atom 4 i tail ∧ lt (pair head env) window)

def Requested (h plan limit head tail env : M) :=
  ∃ q window, lt q limit ∧ Lookup plan q window ∧ Degree head q ∧
    Assignment.Admissible (names h) env ∧ AtWindow window head tail env

def WindowCode (h plan limit rows : M) :=
  ∀ head tail env, At rows head tail env ↔ Requested h plan limit head tail env

private theorem atomDef {n : Nat} {a b : (Fin n → M) → M}
    (tag : Nat) (da : DT a) (db : DT b) :
    DT (fun ρ => atom tag (a ρ) (b ρ)) :=
  dt_pair (dt_const (num tag))
    (dt_pair da (dt_pair db (dt_const (num 0))))

theorem atWindowDefined : Definable₄ (AtWindow (M := M)) := by
  unfold Definable₄ AtWindow
  apply dp_and (app₂ clauseDefined (dt_var 1) (dt_var 2))
  apply dp_or
  · exact dp_lt
      (dt_pair (atomDef 3 (dt_var 1) (dt_var 2)) (dt_var 3)) (dt_var 0)
  · apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (atomDef 4 (dt_var 0) (dt_var 3)))
      (dp_lt (dt_pair (dt_var 2) (dt_var 4)) (dt_var 1))

private theorem admittedDefined (h : M) :
    Definable (Assignment.Admissible (names h)) := by
  unfold Definable Assignment.Admissible
  apply dp_all
  apply dp_all
  exact dp_imp (Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0))
    (app₁ (Tower.defined h) (dt_var 0))

theorem requestedDefined (h plan limit : M) :
    Definable₃ (Requested (M := M) h plan limit) := by
  unfold Definable₃ Requested
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_lt (dt_var 1) (dt_const limit))
    (dp_and (Assignment.dpLookup (dt_const plan) (dt_var 1) (dt_var 0))
      (dp_and (app₂ KeyDegree.defined (dt_var 2) (dt_var 1))
        (dp_and (app₁ (admittedDefined h) (dt_var 4))
          (app₄ atWindowDefined (dt_var 0) (dt_var 2) (dt_var 3) (dt_var 4)))))

theorem AtWindow.parts (row : AtWindow window head tail env) :
    lt head window ∧ lt tail window ∧ lt env window := by
  rcases row.2 with small | ⟨i,equal,small⟩
  · have code := lt_trans (fst_lt_pair (atom 3 head tail) env) small
    exact ⟨lt_trans (Choice.leftSmall 3 head tail) code,
      lt_trans (Choice.rightSmall 3 head tail) code,
      lt_trans (snd_lt_pair (atom 3 head tail) env) small⟩
  · have first := lt_trans (fst_lt_pair head env) small
    have body : lt tail head := by
      rw [equal]
      exact Choice.rightSmall 4 i tail
    exact ⟨first,lt_trans body first,lt_trans (snd_lt_pair head env) small⟩

theorem windowCode {R : M → M → Prop} {n start bottom : M}
    (built : Windows.Plan R n start plan)
    (within : le limit n) (first : Lookup plan (num 0) bottom) :
    ∃ rows, WindowCode h plan limit rows := by
  let F := fun index : M => ∃ head tail env,
    index = pair head (pair tail env) ∧ Requested h plan limit head tail env
  have predicate : Definable F := by
    unfold Definable F
    apply dp_ex
    apply dp_ex
    apply dp_ex
    exact dp_and
      (dp_eq (dt_var 3) (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_var 0))))
      (app₃ (requestedDefined h plan limit) (dt_var 2) (dt_var 1) (dt_var 0))
  obtain ⟨rows,read,_⟩ := Names.code_of predicate (pair bottom (pair bottom bottom)) (by
    rintro index ⟨head,tail,env,rfl,q,window,lower,lookup,_,_,row⟩
    have room := built.belowFirst (le_trans (.inl lower) within) lookup first
    have bounds := row.parts
    exact pair_lt_pair (lt_of_lt_of_le bounds.1 room)
      (pair_lt_pair (lt_of_lt_of_le bounds.2.1 room) (lt_of_lt_of_le bounds.2.2 room)))
  refine ⟨rows,?_⟩
  intro head tail env
  change bit rows (pair head (pair tail env)) ↔ _
  rw [read]
  constructor
  · rintro ⟨otherHead,otherTail,otherEnv,equal,request⟩
    have first := pair_inj equal
    have second := pair_inj first.2
    simpa only [first.1,second.1,second.2] using request
  · exact fun request => ⟨head,tail,env,rfl,request⟩

theorem WindowCode.valid (code : WindowCode h plan limit rows) : Valid rows := by
  intro head tail env hit
  obtain ⟨_,_,_,_,_,_,row⟩ := (code head tail env).mp hit
  exact row.1

theorem WindowCode.atMost (code : WindowCode h plan (S r) rows) : AtMost r rows := by
  intro head tail env hit
  obtain ⟨q,_,lower,_,rank,_,_⟩ := (code head tail env).mp hit
  exact ⟨q,rank,lt_succ.mp lower⟩

private theorem headPoint
    (small : lt (pair (atom 3 head tail) env) window) :
    lt (pair head env) window :=
  MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 head tail)) small

/-- The finite cut and the maximum's observations state exactly the
same three raw rule families, including the shorter self-head query. -/
theorem WindowCode.satisfied {P : M → Prop}
    (code : WindowCode h plan limit rows) (predicate : Definable P) :
    Satisfied P rows ↔ ∀ q, lt q limit → MajorWindow.Valid P h plan q := by
  constructor
  · intro satisfied q lower c env window lookup small admitted
    have row (head tail : M) (rank : Degree head q)
        (request : AtWindow window head tail env) :
        Truncate.Read P head env → Truncate.Read P tail env :=
      satisfied head tail env ((code head tail env).mpr
        ⟨q,window,lower,lookup,rank,admitted,request⟩)
    refine ⟨?_,?_,?_⟩
    · intro x y a d shape wf safe sub rank
      subst c
      exact (Truncate.implication predicate (atom 4 x a) d env).mpr
        (row (atom 4 x a) d rank
          ⟨.inl ⟨x,y,a,rfl,wf,safe,sub⟩,.inl small⟩)
    · intro i a b shape wa wb absent rank
      subst c
      exact (Truncate.implication predicate
        (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
        (row _ _ rank
          ⟨.inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,absent⟩),.inl small⟩)
    · intro i a shape wf rank yes
      subst c
      exact row (atom 4 i a) a rank
        ⟨.inr (.inr ⟨i,a,rfl,rfl,wf⟩),.inr ⟨i,rfl,small⟩⟩ yes
  · intro valid head tail env hit yes
    obtain ⟨q,window,lower,lookup,rank,admitted,law,point⟩ :=
      (code head tail env).mp hit
    rcases point with small | ⟨i,shape,small⟩
    · rcases law with ⟨i,j,a,headEqual,wf,safe,sub⟩ |
        ⟨i,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
        ⟨i,a,headEqual,tailEqual,wf⟩
      · subst head
        exact (Truncate.implication predicate (atom 4 i a) tail env).mp
          ((valid q lower _ env window lookup small admitted).1
            i j a tail rfl wf safe sub rank) yes
      · subst head tail
        exact (Truncate.implication predicate
          (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mp
          ((valid q lower _ env window lookup small admitted).2.1
            i a b rfl wa wb absent rank) yes
      · subst head tail
        exact (valid q lower _ env window lookup (headPoint small) admitted).2.2
          i a rfl wf rank yes
    · subst head
      have wf : WF tail := NormImages.wfAll (code.valid.headWF hit)
      exact (valid q lower _ env window lookup small admitted).2.2
        i tail rfl wf rank yes

#print axioms atWindowDefined
#print axioms windowCode
#print axioms WindowCode.valid
#print axioms WindowCode.satisfied
end LTF.RULES.RankTail.FiniteCut
