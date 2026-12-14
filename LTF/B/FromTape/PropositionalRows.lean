import LTF.B.FromTape.GuardLift

/-! Read a propositional part of the input at depth zero. At an
implication the antecedent uses the opposite arrow. We therefore keep
two object proofs for one and the same output. No functionality claim
for the implementation Horn predicate is required. -/
namespace LTF.B.FromTape.PropositionalRows
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Pad (Both)
open Translate (Actual Checked Derives)
variable {M : Type} [Ops M] {B c l a b f g i : M}

def Boundary (p : M) :=
  ∃ s t, p = A.Model.node 6 s t ∨ p = A.Model.node 7 s t ∨
    p = A.Model.node 11 s t ∨ p = A.Model.node 12 s t

def AtomicOrBounded (B c l : M) :=
  ∀ p f, H.Seen B c l 1 [num 0,p,f] → Boundary p → Formed f →
    ∀ v, Derives (H.pack 4 [p,num 0,v]) → Formed v → Both f v

/-- In the two premises the source row and the target Horn row
refer to the very same arithmetic block. -/
def PositivePrefix (B c l : M) :=
  ∀ j p z g, p ≠ Bottom.bot →
    H.Seen B c l 2 [num 0,pair (S j) p,Source.exS (num 0) (Source.andS z g)] →
    H.Seen B c l 2 [S (num 0),pair j p,g] → Formed (Source.andS z g) →
    ∀ v, Derives (H.pack 5 [j,p,S (num 0),v]) → Formed v →
      Natural.Move z g v

def Matched (a f : M) :=
  ∃ v, Derives (H.pack 4 [a,num 0,v]) ∧ Both f v

/-- Only the existential choice made at the leaf is needed later. -/
def Leaves (B c l : M) :=
  ∀ p f, H.Seen B c l 1 [num 0,p,f] → Boundary p → Formed f → Matched p f

theorem matched_def : Definable₂ (Matched (M := M)) := by
  have dd := Translate.derives_def (M := M)
  have db := LTF.B.FromTape.derives_def (M := M)
  unfold Definable₂ Matched Both
  apply dp_ex
  apply dp_and
  · exact app₁ dd (dPair (dt_const (num 4)) (dPair (dt_var 1) (dPair (dt_const (num 0)) (dPair (dt_var 0) (dt_const (num 0))))))
  · exact dp_and
      (app₂ db (dt_var 2) (dt_var 0))
      (app₂ db (dt_var 0) (dt_var 2))

variable [IsPA M]

private theorem atBoundary (ok : Checked B c l) (leaf : AtomicOrBounded B c l)
    (e : H.Seen B c l 1 [num 0,a,f]) (ha : Boundary a) (hf : Formed f) :
    Matched a f := by
  obtain ⟨v,w,d⟩ := Translate.matrix_exists ok e
  exact ⟨v,d,leaf a f e ha hf v d w⟩

theorem Matched.imp (u : Matched a f) (v : Matched b g) :
    Matched (A.Model.node 8 a b) (Source.impS f g) := by
  obtain ⟨p,dp,ef⟩ := u
  obtain ⟨q,dq,eg⟩ := v
  exact ⟨Source.impS p q,Translate.implication_row dp dq,ef.imp eg⟩

theorem Matched.conj (u : Matched a f) (v : Matched b g) :
    Matched (A.Model.node 9 a b) (Source.andS f g) := by
  obtain ⟨p,dp,ef⟩ := u
  obtain ⟨q,dq,eg⟩ := v
  exact ⟨Source.andS p q,Translate.conjunction_row dp dq,ef.conj eg⟩

/-- Induction is on addresses of the independent tape. It need not be
a standard tape or an externally well-founded term. -/
theorem matrixOfLeaves (ok : Checked B c l) (leaf : Leaves B c l)
    (e : H.Seen B c l 1 [num 0,a,f]) (hf : Formed f) : Matched a f := by
  let P := fun j => lt j l → ∀ p w, H.Digit B c j (H.pack 1 [num 0,p,w]) →
    Formed w → Matched p w
  have dp : Definable P := by
    have dd := H.digit_def B c
    have dm := matched_def (M := M)
    have dw := Syntax.formed_def (M := M)
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    · apply dp_all
      apply dp_all
      apply dp_imp
      · exact app₂ dd (dt_var 2) (dPair (dt_const (num 1)) (dPair (dt_const (num 0)) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
      · exact dp_imp (app₁ dw (dt_var 0))
          (app₂ dm (dt_var 1) (dt_var 0))
  obtain ⟨j,hj,dj⟩ := e
  suffices t : P j from t hj a f dj hf
  apply strong_induction_on j dp
  intro n ih hn p w dig hw
  obtain ⟨r,hr,st⟩ := ok n hn
  rw [H.digit_unique hr dig] at st
  have get {s y : M} (h : H.Seen B c n 1 [num 0,s,y]) (hy : Formed y) : Matched s y := by
    obtain ⟨k,hk,dk⟩ := h
    exact ih k hk (lt_trans hk hn) s y dk hy
  have endAt (bnd : Boundary p) : Matched p w :=
    leaf p w ⟨n,hn,dig⟩ bnd hw
  rcases st.matrix with ⟨rfl,rfl⟩|⟨s,t,y,z,row⟩
  · exact ⟨_,Translate.false_row (num 0),Pad.same hw⟩
  rcases row with ⟨_,_,eq⟩|⟨hs,ht,eq⟩|⟨_,_,eq⟩
  · exact endAt ⟨s,t,eq.imp And.left (fun h => Or.inl h.1)⟩
  · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := children hw
      exact (get hs h.1).imp (get ht h.2)
    · have h := children (Bottom.inner hw)
      exact (get hs h.1).conj (get ht (Bottom.inner h.2))
  · exact endAt ⟨s,t,.inr (.inr (eq.imp And.left And.left))⟩

theorem blockOfLeaves (ok : Checked B c l) (leaf : Leaves B c l)
    (binder : PositivePrefix B c l)
    (e : H.Seen B c l 2 [num 0,a,f]) (out : ¬ Bottom.Ends a) (hf : Formed f) :
    ∃ v, Formed v ∧ Ordinary a v ∧ Link f v := by
  obtain ⟨i,hi,di⟩ := e
  obtain ⟨r,hr,st⟩ := ok i hi
  rw [H.digit_unique hr di] at st
  obtain ⟨k,p,rfl,h⟩ := st.block
  rcases h with ⟨rfl,hp⟩ | ⟨j,g,rfl,hg,rfl⟩
  · obtain ⟨v,d,eq⟩ := matrixOfLeaves ok leaf (Source.earlier hi hp) hf
    exact ⟨v,eq.1.2.1,Translate.empty_row d,eq.1.2.2⟩
  · let z := Translate.Graph.natZ (num 0 : M) (S (num 0))
    have here : H.Seen B c l 2 [num 0,pair (S j) p,Source.exS (num 0) (Source.andS z g)] :=
      ⟨i,hi,di⟩
    have prev := Source.earlier hi hg
    obtain ⟨t,q,v,eq,w,d⟩ := Translate.block_exists ok prev
    obtain ⟨ht,hq⟩ := pair_inj eq
    subst t q
    have ne : p ≠ Bottom.bot := fun h => out ⟨S j,by rw [h]⟩
    have ws : Formed (Source.andS z g) := Bottom.inner (Bottom.body (Bottom.inner hf))
    have wt := Syntax.conj (Translate.guardAt_formed (num 0)) w
    have opened := binder j p z g ne here prev ws v d w
    have cmp := opened.opened.close ws wt
    exact ⟨_,cmp.2.1,Translate.finish_row (Translate.extend_row (d := num 0) d),cmp.2.2⟩

theorem allLeaves (ok : Checked B c l) (leaf : AtomicOrBounded B c l) :
    Leaves B c l :=
  fun p f => atBoundary (a := p) (f := f) ok leaf

theorem matrix (ok : Checked B c l) (leaf : AtomicOrBounded B c l)
    (e : H.Seen B c l 1 [num 0,a,f]) (hf : Formed f) : Matched a f :=
  matrixOfLeaves ok (allLeaves ok leaf) e hf

theorem block (ok : Checked B c l) (leaf : AtomicOrBounded B c l)
    (binder : PositivePrefix B c l)
    (e : H.Seen B c l 2 [num 0,a,f]) (out : ¬ Bottom.Ends a) (hf : Formed f) :
    ∃ v, Formed v ∧ Ordinary a v ∧ Link f v :=
  blockOfLeaves ok (allLeaves ok leaf) binder e out hf

end LTF.B.FromTape.PropositionalRows
