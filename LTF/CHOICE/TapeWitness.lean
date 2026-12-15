import LTF.CHOICE.TapeConsistency
import LTF.RULES.KeyNames

/-! At a negative universal decision we add one actual raw substitution
at a fresh free name. Its reverse certificate makes this conservative. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.LA2.Checker (Subst)
open LTF.EXPORT.SchemeLogic
open LTF.RULES.Key (freeKey)

theorem generalizeRight (i : M) (d : Implies p q) (off : Absent p i) :
    Implies p (universal i q) :=
  ⟨d.1,Formed.all i d.2.1,builtMP (builtDist i d.1 d.2.1 off) (builtGen i d.2.2)⟩

theorem renameBack (w : WF p) (r : Rename p x y q) :
    Implies (universal y q) (universal x p) := by
  have d : Implies (universal y q) p :=
    ⟨Formed.all y (formed r.1),formed w,builtInst (formed r.1) (formed w) r.2.2.2⟩
  exact generalizeRight x d (Absent.all y r.2.1)

theorem witness (hp : Consistent p) (wa : WF a)
    (no : Implies p (notCode (universal x a))) (off : Absent p y) (r : Rename a x y b) :
    Consistent (andCode p (notCode b)) := by
  apply chooseFalse hp r.1
  intro yes
  exact noContradiction hp ((generalizeRight y yes off).trans (renameBack wa r)) no

def Offer (n q : M) :=
  ∀ x a, n = universal x a → ∃ z b, lt n (freeKey z) ∧
    Subst x (freeKey z) a b ∧ Implies q (notCode b)

def Decides (n q : M) :=
  WF n → Implies q n ∨ (Implies q (notCode n) ∧ Offer n q)

theorem offerDef : Definable₂ (Offer (M := M)) := by
  unfold Definable₂ Offer universal A.Model.node freeKey
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply dp_eq
    · apply dt_var
    repeat' first | apply dt_pair | apply dt_const | apply dt_var
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact dp_lt (dt_var 4) (dt_pair (dt_const (num 1)) (dt_var 1))
  exact dp_and (app₄ substDef (dt_var 3)
    (dt_pair (dt_const (num 1)) (dt_var 1)) (dt_var 2) (dt_var 0))
    (app₂ impliesDefinable (dt_var 5)
      (dt_pair (dt_const (num 2)) (dt_pair (dt_var 0) (dt_const (num 0)))))

theorem decidesDef : Definable₂ (Decides (M := M)) := by
  unfold Definable₂ Decides
  exact dp_imp (app₁ RULES.NormImages.wfDefined (dt_var 0))
    (dp_or (app₂ impliesDefinable (dt_var 1) (dt_var 0))
      (dp_and (app₂ impliesDefinable (dt_var 1)
        (dt_pair (dt_const (num 2)) (dt_pair (dt_var 0) (dt_const (num 0)))))
        (app₂ offerDef (dt_var 0) (dt_var 1))))

private theorem extendNegative (hp : Consistent p) (wa : WF a)
    (no : Implies p (notCode (universal x a))) :
    ∃ q, Consistent q ∧ Implies q p ∧ Offer (universal x a) q := by
  let z := add p (universal x a)
  have hi : lt (universal x a) (freeKey z) :=
    lt_of_le_of_lt (le_add_left ..) (snd_lt_pair ..)
  have off : Absent p (freeKey z) :=
    fresh hp.1 (le_trans (le_add_right ..) (le_of_lt (snd_lt_pair ..)))
  have ne : x ≠ freeKey z := by
    intro e
    have h : lt x (freeKey z) := lt_trans (left_lt 4 x a) hi
    rw [e] at h
    exact lt_irrefl _ h
  obtain ⟨b,s,r⟩ := renameFresh wa ne (le_of_lt (lt_trans (right_lt 4 x a) hi))
  refine ⟨_,witness hp wa no off r,andLeft (formed hp.1) (formed r.1).not,?_⟩
  intro i c eq
  have h := pair_inj (pair_inj eq).2
  have hx : x = i := h.1
  have ha : a = c := (pair_inj h.2).1
  subst i
  subst c
  exact ⟨z,b,hi,s,andRight (formed hp.1) (formed r.1).not⟩

theorem extend (hp : Consistent p) (n : M) :
    ∃ q, Consistent q ∧ Implies q p ∧ Decides n q := by
  by_cases w : WF n
  · rcases branch hp w with pos | neg
    · exact ⟨_,pos,andLeft (formed hp.1) (formed w),
        fun _ => .inl (andRight (formed hp.1) (formed w))⟩
    have l := andLeft (formed hp.1) (formed w).not
    have r := andRight (formed hp.1) (formed w).not
    by_cases form : ∃ x a, n = universal x a
    · obtain ⟨x,a,rfl⟩ := form
      obtain ⟨q,hq,sub,charge⟩ := extendNegative neg (RULES.NormImages.wfAll w) r
      exact ⟨q,hq,sub.trans l,fun _ => .inr ⟨sub.trans r,charge⟩⟩
    exact ⟨_,neg,l,fun _ => .inr ⟨r,fun i b eq => (form ⟨i,b,eq⟩).elim⟩⟩
  exact ⟨p,hp,Implies.refl (formed hp.1),fun wf => (w wf).elim⟩

#print axioms witness
#print axioms extend
end LTF.CHOICE.Henkin
