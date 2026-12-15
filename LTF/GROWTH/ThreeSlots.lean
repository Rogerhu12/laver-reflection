import LTF.GROWTH.Double

/-! Bind parameters above x, c, z. The substitution trace uses row
tag 3. Its internal certificate has matrix kind 2 and depth 3. -/
namespace LTF.GROWTH
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E V Stable stable_tag st_more st_nil stable_slot e_records e_inst)
open LaverReflection (slot N tag both trace substRule eqn)
open LTF.H6.Special (Aligned root cons substitution)
variable {M : Type} [Ops M] [IsPA M] {p r a x y z : M}

def bindsThree (s p a r : LaverReflection.T) : LaverReflection.F :=
  both (trace substRule 3 [a,N 3,p,r])
    (eqn s (LaverReflection.node 13 (N 0)
      (LaverReflection.node 14 (N 0) (LaverReflection.node 14 (N 0) r))))

private theorem threeCert
    (inst : Sequence.Instance (pair (num 3) p) a (pair (num 3) r)) :
    Instantiated₃ p a r := by
  let e := ext (num 0) (ext (pair (num 3) r) (ext (num 0) (ext a
    (ext (pair (num 3) p) Fin.elim0))))
  have got : sat e I.Direct.independent.inst :=
    (e_inst e (stable_slot (by decide : 0 < 5)) (stable_slot (by decide : 1 < 5))
      (stable_slot (by decide : 3 < 5))).mpr inst
  obtain ⟨d,u,v,b,c,l,hs,ht,tape,last⟩ := H.read_inst e got
  change pair (num 3) p = pair d u at hs
  change pair (num 3) r = pair d v at ht
  obtain ⟨rfl,rfl⟩ := pair_inj hs
  have same := (pair_inj ht).2
  subst v
  exact tape.cert last

theorem readThree (e : Fin 5 → M)
    (test : E e (bindsThree (slot 0) (slot 2) (slot 3) (slot 4))) :
    e 4 = doubleCode (e 0) ∧ Instantiated₃ (e 2) (e 1) (e 0) := by
  obtain ⟨trace,code⟩ := (sat_and ..).mp test
  have sn : Stable 5 (N 3) := ⟨by intros; rfl⟩
  have st : Stable 5 (tag 3 [slot 3,N 3,slot 2,slot 4]) :=
    stable_tag _ (st_more (stable_slot (by decide : 3 < 5))
      (st_more sn (st_more (stable_slot (by decide : 2 < 5))
        (st_more (stable_slot (by decide : 4 < 5)) st_nil))))
  exact ⟨code,threeCert ⟨num 3,e 2,e 0,rfl,rfl,(e_records e st).mp trace⟩⟩

theorem original₃ (h : Instantiated₃ p a r) (w : Valued₃ r x y z) :
    Holds p (pair z (pair y (pair x a))) := by
  have matchSlots : Aligned a (num 3) (pair z (pair y (pair x a))) (pair z (pair y (pair x (num 0)))) := by
    rw [numeral 2,numeral 1,numeral 0]
    exact cons (cons (cons (root a) x) y) z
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

#print axioms readThree
#print axioms original₃
end LTF.GROWTH
