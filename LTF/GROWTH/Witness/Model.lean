import LTF.GROWTH.Witness.Charge
import LTF.GROWTH.Witness.Fit
import LTF.TOPQUOT.JointPair

/-! Failure at every length would give arbitrarily long simultaneous
samples, and hence a single pair of definable branches. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity.Expiry (written)

variable {M : Type} [Ops M] [IsPA M] {D : M} {r : Obstruction M}

def Bad (r : Obstruction M) := ∀ l, lt (num 0) l → ∃ η, Trial.Realizes η l ∧
  ∃ x, Trial.Fits η x ∧ r.fails x (η 26)

theorem cofinal (bad : Bad r) (D n : M) :
    ∃ k u f, lt n k ∧ TOPQUOT.Joint D (Observed r) k (bit u) (bit f) := by
  let k := pair (pair n (num 1)) (num DESCENT.Trial.supportCost)
  let d := pair (DESCENT.Trial.fresh k) (pair (num 20) k)
  let l := pair (S d) (TOPJOIN.cost D k k)
  have large : lt (pair n (num 1)) k := fst_lt_pair ..
  have lk := lt_trans (snd_lt_pair ..) large
  have width : lt (pair (num 20) k) d := snd_lt_pair ..
  have room : le (DESCENT.Trial.fresh k) d := le_of_lt (fst_lt_pair ..)
  have base : le (num 20) d := le_of_lt (lt_trans (fst_lt_pair ..) width)
  have len : le (TOPJOIN.cost D k k) l := le_of_lt (snd_lt_pair ..)
  have left : lt (S d) l := fst_lt_pair ..
  have long := lt_trans (lt_of_lt_of_le (num_lt.mpr (by decide : 3 < 20)) base)
    (lt_trans (lt_succ_self _) left)
  obtain ⟨η,yes,x,fits,none⟩ := bad l (lt_trans (num_lt.mpr (by decide : 0 < 3)) long)
  obtain ⟨T⟩ := decode yes
  obtain ⟨W⟩ := ramp yes fits T
  have more := lt_of_lt_of_le left T.high
  have hi := lt_trans (lt_succ_self _) more
  have size := lt_trans (lt_trans (snd_lt_pair ..) width) (lt_trans hi T.budget)
  have pos := lt_trans lk size
  obtain ⟨z,P,raw,rank,p,g⟩ := Heredity.LayerCode.build T.T (lt_trans zero_lt_one pos) (η 26)
  obtain ⟨v,tbl,logic⟩ := written T.sync.toChain g p hi
  obtain ⟨A,take⟩ := DESCENT.Digit.chargeInput (D := D) T.sync.toChain g p tbl hi pos
    long (lt_trans zero_lt_one lk) room (le_of_lt width) none
  obtain ⟨u,w,o,last,sc,marks,init,post,record⟩ :=
    scored T.sync W tbl hi pos base more lk room (le_of_lt width) len A
  obtain ⟨f,out⟩ := take (w := w) (o := o) (last := last) sc init post record
  exact ⟨k,u,f,lt_trans (fst_lt_pair ..) large,
    TOPQUOT.scoredGround tbl logic pos size (le_of_lt (snd_lt_pair ..)) base sc,marks,out⟩

theorem model (bad : Bad r) (D : M) :
    ∃ (V F : M → Prop) (d : Definable V) (t : DESCENT.Trial.Truth V) (a : DESCENT.Trial.Atomic V)
      (_L : TOPQUOT.Kit (TOPQUOT.ofTrial d t a).raw), Definable F ∧ TOPJOIN.Common D V ∧
      TOPQUOT.Together V F (Observed r) := by
  have defQ : RULES.Definable₃ (fun k v f : M => Observed r k (bit v) (bit f)) :=
    app₄ (observedDef r) (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 0)
  obtain ⟨V,F,d,t,h,df,⟨L⟩,marks,s⟩ :=
    TOPQUOT.jointKit (Q := Observed r) defQ (cofinal bad D)
  exact ⟨V,F,d,t,h,L,df,marks,s.together⟩

#print axioms model
end LTF.GROWTH.Witness
