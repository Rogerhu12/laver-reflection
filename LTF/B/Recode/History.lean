import LTF.B.Recode.Iter

/-! A finite set of suffixes of a source tape. Every nonempty member
exhibits its actual earlier suffix and a produced proof of its formula.
It suffices for reading arbitrary relative references. -/
namespace LTF.B.Recode
open LTF.A.Model
open HeadCheck (Runs table nonzero)

variable {M : Type} [Ops M]

def History (s b : M) := ∀ x, bit s x → lt x b ∧
  (x = num 0 ∨ ∃ q r p, x = HeadCheck.row q r p ∧ Built q ∧ bit s p)

def Saved (p : M) := ∃ s b, History s b ∧ bit s p

private theorem suffixDefinable (P : M → Prop) (db : Definable P) :
    Definable (fun p => ∃ s b, (∀ x, bit s x → lt x b ∧
      (x = num 0 ∨ ∃ q r t, x = HeadCheck.row q r t ∧ P q ∧ bit s t)) ∧ bit s p) := by
  unfold HeadCheck.row bit pair S
  definable

theorem savedDefinable : Definable (Saved (M := M)) :=
  suffixDefinable Built builtDefinable

variable [IsPA M]

theorem savedEmpty : Saved (num 0 : M) := by
  have dz : Definable (fun x : M => x = num 0) := by definable
  obtain ⟨s,put,get⟩ := table dz (num 1)
  refine ⟨s,num 1,?_,put _ zero_lt_one rfl⟩
  intro x hx
  have e := get x hx
  exact ⟨by rw [e]; exact zero_lt_one,Or.inl e⟩

theorem savedCons {p q : M} (hp : Saved p) (hq : Built q) (r : M) :
    Saved (HeadCheck.row q r p) := by
  obtain ⟨s,b,h,hp⟩ := hp
  let x := HeadCheck.row q r p
  let B := S (add b x)
  have hb : lt b B := lt_succ.mpr (le_add_right _ _)
  have hx : lt x B := lt_succ.mpr (le_add_left _ _)
  have dp : Definable (fun z : M => bit s z ∨ z = x) := by
    unfold bit pair S
    definable
  obtain ⟨t,put,get⟩ := table dp B
  have move (z : M) (hz : bit s z) : bit t z :=
    put z (lt_trans (h z hz).1 hb) (.inl hz)
  refine ⟨t,B,?_,put x hx (.inr rfl)⟩
  intro z hz
  rcases get z hz with old | eq
  · obtain ⟨ltz,empty | ⟨a,u,v,e,ha,hv⟩⟩ := h z old
    · exact ⟨lt_trans ltz hb,.inl empty⟩
    · exact ⟨lt_trans ltz hb,.inr ⟨a,u,v,e,ha,move v hv⟩⟩
  · exact ⟨by rw [eq]; exact hx,.inr ⟨q,r,p,eq,hq,move p hp⟩⟩

theorem History.tail {s b z w : M} (h : History s b) (hz : bit s z)
    (hw : Runs Raw.A.id.tl z w) : bit s w := by
  rcases (h z hz).2 with e | ⟨q,r,p,e,_,hp⟩
  · obtain ⟨u,hu,⟨_,he⟩ | ⟨v,hv⟩⟩ := HeadCheck.runTl hw
    · rw [he,← e]
      exact hz
    · exact (nonzero v w (hv.symm.trans ((HeadCheck.runId hu).trans e))).elim
  · rw [e] at hw
    rw [HeadCheck.sndOf hw]
    exact hp

theorem History.drop {s b z x : M} {a k : Raw.A} (h : History s b)
    (init : ∀ u, Runs a x u → bit s u) (hd : Runs (.iter Raw.A.id.tl a k) x z) :
    bit s z := by
  have dp : Definable (fun j => bit s j) := by
    unfold bit pair S
    definable
  exact iterClosed dp b (fun j hj => (h j hj).1) init (fun _ _ => h.tail) hd

end LTF.B.Recode
