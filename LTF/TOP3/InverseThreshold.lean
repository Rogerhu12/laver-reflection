import LTF.TOP3.InverseBranch

/-! T3-R. The exponent in a recognized period instance fits the
original budget before any use of the translated proof or its rows. -/
namespace LTF.TOP3.High.Inverse
open Laver.Arith (Term BForm matrix)
open LTF.A.Model
open LTF.H6.Special (Instance)
variable {M : Type} [Ops M] [IsPA M] {a b s t k x z u : M}

private def Runs (s t k a : M) (p : BForm 3) :=
  ∀ z, Joint s t (num 2) 2 (num (A.encodeBd p).code) z → le k (add z a)

private theorem step {x z k a : M} (h : le k (add x a)) (r : lt x z) : le k (add z a) :=
  le_trans h (le_of_lt (add_lt_add_right r _))

private theorem atPower (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    (p : Term 3) (h : Joint s t (num 2) 1
      (num (A.encodeTerm (.pow p (.var 2))).code) z) :
    le k (add z a) := by
  rw [A.encodeTerm,A.Tm.code,num_pair,num_pair] at h
  obtain ⟨x,hx,j⟩ := throughPower f g h
  rw [A.encodeTerm,A.Tm.code,num_pair,num_pair] at j
  exact step (atSlot f g j) hx

private theorem atTest (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    (p q : Term 3) : Runs s t k a (.lt p (.pow q (.var 2))) := by
  intro z h
  rw [A.encodeBd,A.Bd.code,num_pair,num_pair] at h
  obtain ⟨x,hx,j⟩ := throughLess f g h
  exact step (atPower f g q j) hx

private theorem neg (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    {p : BForm 3} (tst : Runs s t k a p) : Runs s t k a (.neg p) := by
  intro z h
  rw [A.encodeBd,A.Bd.code,num_pair,num_pair] at h
  obtain ⟨x,hx,j⟩ := throughImp f g h
  exact step (tst x j) hx

private theorem left (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    {p q : BForm 3} (tst : Runs s t k a p) : Runs s t k a (.and p q) := by
  intro z h
  rw [A.encodeBd,A.Bd.code,num_pair,num_pair] at h
  obtain ⟨x,hx,j⟩ := (throughConj f g h).1
  exact step (tst x j) hx

private theorem right (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    {p q : BForm 3} (tst : Runs s t k a q) : Runs s t k a (.and p q) := by
  intro z h
  rw [A.encodeBd,A.Bd.code,num_pair,num_pair] at h
  obtain ⟨x,hx,j⟩ := (throughConj f g h).2
  exact step (tst x j) hx

private theorem atMatrix (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t) :
    Runs s t k a matrix := by
  unfold matrix Laver.Arith.certF
  apply right f g
  apply right f g
  apply right f g
  apply left f g
  apply neg f g
  exact atTest f g _ _

theorem threshold (first : Instance b a u)
    (fixed : Instance (num A.sigmaBlock.code) (pair k (num 0)) u) :
    lt k (add b a) := by
  obtain ⟨d,p,y,h,e,s,f,c⟩ := fixed
  have r : (num A.sigmaBlock.code : M) = pair (num 2) (num (A.encodeBd matrix).code) :=
    num_pair 2 (A.encodeBd matrix).code
  obtain ⟨rfl,rfl⟩ := pair_inj (h.symm.trans r)
  obtain ⟨d',q,w,hb,e',t,g,l⟩ := first
  obtain ⟨rfl,rfl⟩ := pair_inj (e'.symm.trans e)
  rw [hb]
  exact lt_of_le_of_lt (atMatrix f g q ⟨_,c,l⟩) (add_lt_add_right (snd_lt_pair ..) _)

#print axioms threshold
end LTF.TOP3.High.Inverse
