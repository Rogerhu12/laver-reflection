import LTF.Transfer.Language.Check
import LTF.GROWTH.ThreeSlots
import LTF.A.InstanceTotal

/-! Keep a protected prefix while substituting the possibly nonstandard
parameter list. The same certificate supplies both formation of the
result and the concrete substitution tape used in the growth formulas. -/
namespace LTF.Transfer.Language
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E Stable stable_slot stable_tag st_more st_nil)
open LaverReflection (slot N tag trace substRule)
variable {M : Type} [Ops M] {a l d p r : M}

/-- Slots in declaration order are the sentence, its translation,
the source matrix, the parameter list, and the resulting matrix. -/
def env (s q p a r : M) : Fin 5 → M :=
  ext r (ext a (ext p (ext q (ext s Fin.elim0))))

variable [IsPA M]

theorem instantiate (ha : Drops a l (num 0)) (hp : Formed (pair d p) l) :
    ∃ r, Inst.Cert a (num 2) p d r ∧ Formed (pair d r) (num 0) := by
  obtain ⟨k,x,y,e,h⟩ := Inst.internal_total ha hp
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact ⟨y,h,Inst.closed_result h⟩

theorem recordAt (e : Fin 5 → M) (k : Nat)
    (h : Inst.Cert (e 1) (num 2) (e 2) (num k) (e 0)) :
    E e (trace substRule 3 [slot 3,N k,slot 2,slot 4]) := by
  have sn : Stable 5 (N k) := ⟨by intros; rfl⟩
  have st : Stable 5 (tag 3 [slot 3,N k,slot 2,slot 4]) :=
    stable_tag _ (st_more (stable_slot (by decide : 3 < 5))
      (st_more sn (st_more (stable_slot (by decide : 2 < 5))
        (st_more (stable_slot (by decide : 4 < 5)) st_nil))))
  exact (Sequence.e_records e st).mpr
    (Sequence.of_cert Sequence.prov_def Sequence.close h)

theorem twoTest (e : Fin 5 → M)
    (h : GROWTH.Instantiated (e 2) (e 1) (e 0))
    (code : e 4 = GROWTH.sentenceCode (e 0)) :
    E e (GROWTH.binds (slot 0) (slot 2) (slot 3) (slot 4)) := by
  unfold GROWTH.binds
  exact (Sequence.e_and ..).mpr ⟨recordAt e 2 h,code⟩

theorem threeTest (e : Fin 5 → M)
    (h : GROWTH.Instantiated₃ (e 2) (e 1) (e 0))
    (code : e 4 = GROWTH.doubleCode (e 0)) :
    E e (GROWTH.bindsThree (slot 0) (slot 2) (slot 3) (slot 4)) := by
  unfold GROWTH.bindsThree
  exact (Sequence.e_and ..).mpr ⟨recordAt e 3 h,code⟩

theorem bindTwo (q : M) (ha : Drops a l (num 0)) (hp : Formed (pair (num 2) p) l) :
    ∃ r, GROWTH.Instantiated p a r ∧ Formed (pair (num 2) r) (num 0) ∧
      E (env (GROWTH.sentenceCode r) q p a r)
        (GROWTH.binds (slot 0) (slot 2) (slot 3) (slot 4)) := by
  obtain ⟨r,h,closed⟩ := instantiate ha hp
  exact ⟨r,h,closed,twoTest (env (GROWTH.sentenceCode r) q p a r) h rfl⟩

theorem bindThree (q : M) (ha : Drops a l (num 0)) (hp : Formed (pair (num 3) p) l) :
    ∃ r, GROWTH.Instantiated₃ p a r ∧ Formed (pair (num 3) r) (num 0) ∧
      E (env (GROWTH.doubleCode r) q p a r)
        (GROWTH.bindsThree (slot 0) (slot 2) (slot 3) (slot 4)) := by
  obtain ⟨r,h,closed⟩ := instantiate ha hp
  exact ⟨r,h,closed,threeTest (env (GROWTH.doubleCode r) q p a r) h rfl⟩

#print axioms bindTwo
#print axioms bindThree
end LTF.Transfer.Language
