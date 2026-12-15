import LTF.Transfer.Compose
import LTF.H.Decode
import LTF.TOPQUOT.Proof

/-! Extract a proof for the identical closed arithmetic instance at the
new checker. The translation code is held fixed during the transfer. -/
namespace LTF.Transfer
open Laver.Arith (PA Form)
open LaverReflection (slot prfTE)
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (Instance e_inst stable_slot)
variable {M : Type} [Ops M] {P Q : Prf}

def marker (u : M) := node 15 u (num 0)
def entry (b a d u q : M) := ext q (ext u (ext d (ext a (ext b Fin.elim0))))

def Translated (u q : M) :=
  sat (ext u (ext q (ext (marker u) Fin.elim0)))
    (LaverReflection.translate (slot 2) (slot 1) 3)

theorem compressed {u q : M} (h : Translated u q) : Graph (marker u) q := by
  unfold Graph arGraph LaverReflection.eitherF LaverReflection.arr
  rw [sat]
  intro _
  apply (sat_ex ..).mpr
  refine ⟨u, (sat_and ..).mpr ⟨?_, h⟩⟩
  rfl

def recordAt (P : Prf) (b a d u q : M) :=
  sat (entry b a d u q) (P (slot 2) (slot 4) 5)

/-- Invariance of the tape test under changing the three unused entries.
This is a syntactic obligation on a checker, independent of its soundness. -/
def Aligned (P : Prf) : Prop :=
  ∀ {A : Type} [Ops A] (b a d u q : A),
    recordAt P b a d u q ↔
      sat (ext d (ext q (ext (marker u) Fin.elim0))) (P (slot 2) (slot 1) 3)

def TranslateAligned : Prop :=
  ∀ {A : Type} [Ops A] (b a d u q : A),
    sat (entry b a d u q) (LaverReflection.translate (slot 3) (slot 4) 5) ↔
      Translated u q

theorem inst_entry (b a d u q : M) :
    sat (entry b a d u q) (LaverReflection.instanceGraph (slot 0) (slot 1) (slot 3) 5) ↔
      Instance b a u :=
  e_inst (entry b a d u q) (stable_slot (by decide : 0 < 5))
    (stable_slot (by decide : 1 < 5)) (stable_slot (by decide : 3 < 5))

def ValidInstance (P : Prf) (b a : M) :=
  ∃ u q, Instance b a u ∧ Translated u q ∧ Proves P (marker u) q

theorem checked_iff (tr : TranslateAligned) (c : Aligned P) (b a : M) :
    (∃ d, sat (ext d (ext a (ext b Fin.elim0)))
      (checkedAt P (slot 0) (slot 1) (slot 2) 3)) ↔ ValidInstance P b a := by
  simp only [checkedAt, LaverReflection.two, LaverReflection.someF,
    LaverReflection.both, sat_ex, sat_and]
  constructor
  · rintro ⟨d,u,q,i,t,p⟩
    exact ⟨u,q,(inst_entry b a d u q).mp i,(tr b a d u q).mp t,d,(c b a d u q).mp p⟩
  · rintro ⟨u,q,i,t,d,p⟩
    exact ⟨d,u,q,(inst_entry b a d u q).mpr i,(tr b a d u q).mpr t,(c b a d u q).mpr p⟩

theorem valid_iff (pr : sat (M := M) Fin.elim0 (EquivAr P Q)) (b a : M) :
    ValidInstance P b a ↔ ValidInstance Q b a := by
  have h := (equiv_iff P Q).mp pr
  constructor
  · rintro ⟨u,q,i,t,p⟩
    exact ⟨u,q,i,t,(h _ _ (compressed t)).mp p⟩
  · rintro ⟨u,q,i,t,p⟩
    exact ⟨u,q,i,t,(h _ _ (compressed t)).mpr p⟩

private theorem reflected_iff [IsPA M] (tr : TranslateAligned) (c : Aligned P) :
    sat (M := M) Fin.elim0 (reflection P) ↔
      ∀ b a : M, ValidInstance P b a → H.TraceEval b a := by
  have shape (b a d : M) :
      sat (ext d (ext a (ext b Fin.elim0))) I.Direct.independent.shape ↔
        ∃ u, Instance b a u :=
    Sequence.e_form (ext d (ext a (ext b Fin.elim0))) (stable_slot (by decide : 0 < 3)) (stable_slot (by decide : 1 < 3))
  change (∀ b a d : M, sat (ext d (ext a (ext b Fin.elim0)))
    (.and I.Direct.independent.shape (checkedAt P (slot 0) (slot 1) (slot 2) 3)) →
      sat (ext d (ext a (ext b Fin.elim0))) I.Direct.independent.truth) ↔ _
  constructor
  · intro h b a hit
    obtain ⟨d,check⟩ := (checked_iff tr c b a).mpr hit
    obtain ⟨u,_,i,_⟩ := hit
    have yes := h b a d ((sat_and ..).mpr ⟨(shape b a d).mpr ⟨u,i⟩,check⟩)
    exact ((H.independent_truth _).mp yes).2
  · intro h b a d hit
    obtain ⟨form,check⟩ := (sat_and ..).mp hit
    exact (H.independent_truth _).mpr ⟨form,h b a ((checked_iff tr c b a).mp ⟨d,check⟩)⟩

theorem reflectAcross (tr : TranslateAligned) (p : Aligned P) (q : Aligned Q) :
    PA (.imp (EquivAr P Q) (.iff (reflection P) (reflection Q))) := by
  apply completeness
  intro A _ _
  rw [sat, sat_iff, reflected_iff tr p, reflected_iff tr q]
  intro h
  exact ⟨fun hp b a v => hp b a ((valid_iff h b a).mpr v),
    fun hq b a v => hq b a ((valid_iff h b a).mp v)⟩

theorem withTransfers (tr : TranslateAligned) (p : Aligned P) (te : Aligned prfTE)
    (toPlus : PA (EquivAr P prfPlus))
    (removeChoice : PA (EquivAr prfPlus prfTE)) :
    PA (.iff LaverReflection.LT (reflection P)) := by
  have h : PA (.iff (reflection P) LaverReflection.RFN) :=
    .mp (reflectAcross tr p te) (throughChoice toPlus removeChoice)
  apply completeness
  intro A _ _
  rw [sat_iff]
  have t := (sat_iff ..).mp (sound (M := A) TOPQUOT.proof Fin.elim0)
  exact t.trans ((sat_iff ..).mp (sound h Fin.elim0)).symm

#print axioms reflectAcross
#print axioms withTransfers
end LTF.Transfer
