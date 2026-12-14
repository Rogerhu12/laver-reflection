import LTF.B.FromTape.MatrixEnv
import LTF.B.FromTape.Restore

/-! Compare two bound formulas under an unchanged context, by opening
both at a common name above the context and both original formulas.
This works for arbitrary internal bodies in either polarity. -/
namespace LTF.B.FromTape.Witness.MatrixEnv
open LTF.A.Model
open Source (allS negS exS)
open Fresh (Shift openAt)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {C x y a b t i j : M}

private theorem smallPair {k : Nat} (h : lt (H.pack k [x,a]) t) : x ≠ t ∧ lt a t := by
  have hx : lt x t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  exact ⟨fun e => lt_irrefl t (e ▸ hx),
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h⟩

private theorem smallNeg (h : lt (negS a) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

private theorem up (p : Shift x t a i) (q : Shift y t b j)
    (hc : lt C t) (ha : lt (allS x a) t) (hb : lt (allS y b) t) (h : Under C i j) :
    Under C (allS x a) (allS y b) := by
  have f := p.forward.specialize p.view.2.1 p.view.2.2.1
  have r := q.backward.specialize q.view.2.2.1 q.view.2.1
  have u := (h.trim f (Implies.refl q.view.2.2.1)).bind
    (Absence.high h.1 hc) (Absence.high f.1 ha)
  have v := r.bindAfter (q.free (smallPair (k := 4) hb).1)
  exact u.trim (Implies.refl f.1) v

theorem Bi.allAt (h : Bi C i j) (p : Shift x t a i) (q : Shift y t b j)
    (hc : lt C t) (ha : lt (allS x a) t) (hb : lt (allS y b) t) :
    Bi C (allS x a) (allS y b) :=
  ⟨up p q hc ha hb h.1,up q p hc hb ha h.2⟩

theorem Bi.exAt (h : Bi C i j) (p : Shift x t a i) (q : Shift y t b j)
    (hc : lt C t) (ha : lt (exS x a) t) (hb : lt (exS y b) t) :
    Bi C (exS x a) (exS y b) := by
  have g : Bi C (negS i) (negS j) := ⟨h.2.turn,h.1.turn⟩
  have u := g.allAt (p.neg (smallPair (k := 4) (smallNeg ha)).2)
    (q.neg (smallPair (k := 4) (smallNeg hb)).2) hc (smallNeg ha) (smallNeg hb)
  exact ⟨u.2.turn,u.1.turn⟩

theorem Bi.all (wa : Formed a) (wb : Formed b)
    (body : ∀ t i j, lt C t → lt (allS x a) t → lt (allS y b) t →
      Shift x t a i → Shift y t b j → Bi C i j) :
    Bi C (allS x a) (allS y b) := by
  let t := pair C (pair (allS x a) (allS y b))
  have ha : lt (allS x a) t := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have hb : lt (allS y b) t := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  have hc : lt C t := fst_lt_pair _ _
  obtain ⟨i,p⟩ := openAt x wa (smallPair (k := 4) ha).2
  obtain ⟨j,q⟩ := openAt y wb (smallPair (k := 4) hb).2
  exact (body t i j hc ha hb p q).allAt p q hc ha hb

theorem Bi.ex (wa : Formed a) (wb : Formed b)
    (body : ∀ t i j, lt C t → lt (exS x a) t → lt (exS y b) t →
      Shift x t a i → Shift y t b j → Bi C i j) :
    Bi C (exS x a) (exS y b) := by
  let t := pair C (pair (exS x a) (exS y b))
  have ha : lt (exS x a) t := lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)
  have hb : lt (exS y b) t := lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _)
  have hc : lt C t := fst_lt_pair _ _
  obtain ⟨i,p⟩ := openAt x wa (smallNeg (smallPair (k := 4) (smallNeg ha)).2)
  obtain ⟨j,q⟩ := openAt y wb (smallNeg (smallPair (k := 4) (smallNeg hb)).2)
  exact (body t i j hc ha hb p q).exAt p q hc ha hb

#check Bi.all
#print axioms Bi.all
#check Bi.ex
#print axioms Bi.ex
end LTF.B.FromTape.Witness.MatrixEnv
