import LTF.GROWTH.Evaluate
import LTF.H.Agree
import LTF.H.Certificate
import LTF.H6.SubMatrix

/-! The original parameter list and the two distinguished slots survive
both substitution and the evaluation trace. No height bound is imposed on
the intermediate values of the bounded matrix. -/
namespace LTF.GROWTH
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E V Stable stable_tag st_more st_nil stable_slot e_records e_inst)
open LaverReflection (slot N tag)
open LTF.H6.Special (Aligned root cons substitution)
variable {M : Type} [Ops M] [IsPA M] {p r a x y : M}

def sentenceCode (r : M) := node 13 (num 0) (node 14 (num 0) r)

def Instantiated (p a r : M) := Inst.Cert a (num 2) p (num 2) r

private theorem instanceCert
    (inst : Sequence.Instance (pair (num 2) p) a (pair (num 2) r)) :
    Instantiated p a r := by
  let e := ext (num 0) (ext (pair (num 2) r) (ext (num 0) (ext a
    (ext (pair (num 2) p) Fin.elim0))))
  have got : sat e I.Direct.independent.inst :=
    (e_inst e (stable_slot (by decide : 0 < 5)) (stable_slot (by decide : 1 < 5))
      (stable_slot (by decide : 3 < 5))).mpr inst
  obtain ⟨d,u,v,b,c,l,hs,ht,tape,last⟩ := H.read_inst e got
  change pair (num 2) p = pair d u at hs
  change pair (num 2) r = pair d v at ht
  obtain ⟨rfl,rfl⟩ := pair_inj hs
  have same := (pair_inj ht).2
  subst v
  exact tape.cert last

theorem readBinds (e : Fin 5 → M)
    (test : E e (binds (slot 0) (slot 2) (slot 3) (slot 4))) :
    e 4 = sentenceCode (e 0) ∧ Instantiated (e 2) (e 1) (e 0) := by
  obtain ⟨trace,code⟩ := (sat_and ..).mp test
  have sn : Stable 5 (N 2) := ⟨by intros; rfl⟩
  have st : Stable 5 (tag 3 [slot 3,N 2,slot 2,slot 4]) :=
    stable_tag _ (st_more (stable_slot (by decide : 3 < 5))
      (st_more sn (st_more (stable_slot (by decide : 2 < 5))
        (st_more (stable_slot (by decide : 4 < 5)) st_nil))))
  exact ⟨code,instanceCert ⟨num 2,e 2,e 0,rfl,rfl,(e_records e st).mp trace⟩⟩

/-- The matrix in the proof is closed except for slots y and x. -/
def Valued (r x y : M) := Holds r (pair y (pair x (num 0)))

theorem original (h : Instantiated p a r) (w : Valued r x y) :
    Holds p (pair y (pair x a)) := by
  have matchSlots : Aligned a (num 2) (pair y (pair x a)) (pair y (pair x (num 0))) := by
    rw [numeral 1,numeral 0]
    exact cons (cons (root a) x) y
  obtain ⟨l,valid⟩ := substitution h matchSlots
  obtain ⟨⟨hp,ha⟩,⟨hr,hz⟩,both⟩ := valid (S l) (lt_succ_self l)
  obtain ⟨s,u,_,_,acc⟩ := has_table (S l)
  obtain ⟨left,right,eq⟩ := both s u acc.closed
  obtain ⟨B,c,i,_,run,rd⟩ := traceOfHolds w
  have bit := run.correct acc hz hr right (v := num 1) ⟨i,lt_succ_self i,rd⟩
  have yes := eq.mpr (bit.2.mp rfl)
  refine ⟨S l,hp,ha,?_⟩
  intro t _ v _ closed
  obtain ⟨ready,agree⟩ := H.agree acc closed hp ha left
  exact ⟨ready,agree.mpr yes⟩

#print axioms readBinds
#print axioms original
end LTF.GROWTH
