import LTF.B.FromTape.Transport
import LTF.B.FromTape.Restore

/-! A common temporary for arbitrary internal binders. The four
substitutions in the descent clause are structural shifts. Their raw
checker runs, absence conditions, and common upper bound are supplied
by this module. -/
namespace LTF.B.FromTape.Witness
open LTF.A.Model
open Source (negS impS andS allS exS)
open Fresh (Shift openAt)
open LTF.B.FromTape.Syntax (Formed)
open Translate (guardAt Derives)
variable {M : Type} [Ops M] {t b e x y : M} {E : M → Prop}

private def cap (x b e : M) := allS x (negS (andS b e))

/-- This invariant asks only how an environment decomposes and how
its extension acts on the guard. It contains no statement about the
derivability of either translated block. -/
def Descend (E : M → Prop) (B c l : M) :=
  ∀ d j a z g v, H.Seen B c l 2 [d,pair (S j) a,exS d (andS z g)] →
    H.Seen B c l 2 [S d,pair j a,g] → Formed (andS z g) →
    Derives (H.pack 5 [j,a,S d,v]) → Formed v →
    ∀ C s u, Env E d (exS d (andS z g)) (exS (add d (num 3)) (andS (guardAt d) v)) C s u →
    ∃ x y b e p q,
      s = exS x (andS b e) ∧ u = exS y (andS p q) ∧
      Formed (andS b e) ∧ Formed (andS p q) ∧
      ∀ t i r k w, lt (allS x (negS (andS b e))) t →
        lt (allS y (negS (andS p q))) t → lt C t →
        Shift x t b i → Shift x t e r → Shift y t p k → Shift y t q w →
        Implies i k ∧ Env E (S d) g v (andS C i) r w

variable [IsPA M]

private theorem unary {a : M} (small : lt (negS a) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) small

private theorem sides {a b : M} {k : Nat} (small : lt (H.pack k [a,b]) t) :
    lt a t ∧ lt b t :=
  ⟨lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) small,
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) small⟩

private theorem openPair (wf : Formed (andS b e)) (h : lt (cap x b e) t) :
    ∃ i r, Shift x t b i ∧ Shift x t e r ∧
      Shift x t (negS (andS b e)) (negS (andS i r)) := by
  have wb := children (Bottom.inner wf)
  have hn := (sides (k := 4) h).2
  have ha := unary hn
  have hm := unary ha
  have he := sides (k := 3) hm
  obtain ⟨i,hi⟩ := openAt x wb.1 he.1
  obtain ⟨r,hr⟩ := openAt x (Bottom.inner wb.2) (unary he.2)
  exact ⟨i,r,hi,hr,((hi.imp (hr.neg he.2) hm).neg ha).neg hn⟩

theorem Descend.openings {B c l : M} (h : Descend E B c l) : Openings E B c l := by
  intro d j a z g v row prev wf prog formed C s u env
  obtain ⟨x,y,b,e,p,q,rfl,rfl,ws,wu,down⟩ := h d j a z g v row prev wf prog formed C s u env
  let t := pair (cap x b e) (pair (cap y p q) C)
  have fs : lt (cap x b e) t := fst_lt_pair _ _
  have ft : lt (cap y p q) t := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have fc : lt C t := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  obtain ⟨i,r,hi,hr,rs⟩ := openPair ws fs
  obtain ⟨k,w,hk,hw,rt⟩ := openPair wu ft
  have ne : x ≠ t := fun e => lt_irrefl t (e ▸ (sides (k := 4) fs).1)
  exact ⟨x,y,b,e,p,q,t,i,r,k,w,rfl,rfl,ws,wu,rt.forward,ft,fc,rs.backward,
    rs.free ne,down t i r k w fs ft fc hi hr hk hw⟩

def Frames : Prop := ∀ (D : Type) [Ops D] [IsPA D], ∃ F : D → Prop,
      Paired.Rules F ∧
      (∀ f v, Formed f → Formed v → Env F (num 0) f v initial f v) ∧
      ∀ B c l, Translate.Checked B c l → Descend F B c l

theorem ofDescent (input : UpperInput) (body : EmbeddingStep) (build : Frames) :
    I.Direct.Recode I.Direct.independent I.Direct.implementation := by
  apply recodeOfAlignment input body
  intro D ops pa
  obtain ⟨F,r,start,steps⟩ := build D
  exact ⟨F,r,start,fun B c l ok => (steps B c l ok).openings⟩

#check Descend.openings
#print axioms Descend.openings
#check ofDescent
#print axioms ofDescent
end LTF.B.FromTape.Witness
