import LTF.TOPJOIN.SeedDef
import LTF.TOPJOIN.PayWindow

/-! Initialize the original table at the end of the fixed prefix,
before any formula or arithmetic decision. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}

theorem distinctNum {m n : Nat} (a : m ≠ n) : (num m : M) ≠ num n :=
  fun h => a (num_inj.mp h)

theorem firstNum : (first : M) = num 4 := (num_pair 2 0).symm
theorem lowerNum : (lower : M) = num 8 := (num_pair 3 0).symm
theorem graphNum : (graph : M) = num 16 := (num_pair 4 0).symm
theorem upperNum : (upper : M) = num 34 := by
  rw [upper,shift,lowerNum]
  exact (num_pair 1 8).symm

theorem assemble (R : Apparatus L g p D f) (base : le (num 20) d) :
    ∃ a, (Env.slots (finite g p) d).ok (floorAt L D 20) a ∧
      Env.At d b a (num 1) bottom ∧ Env.At d b a first R.start ∧
      Env.At d b a lower R.left ∧ Env.At d b a graph R.record := by
  have index {m : Nat} (p : m < 20) := lt_of_lt_of_le (num_lt.mpr p) base
  have top := L.front _ R.limit
  have start := (slots g p).extend R.bottomOk top.start (top.bound (zero_le _))
  obtain ⟨a,va,ta⟩ := Env.seed (finite g p) d start
  obtain ⟨b₀,vb,ob,tb⟩ := Env.install (finite g p) va (index (by decide : 4 < 20)) R.sourceOld
  obtain ⟨c₀,vc,oc,tc⟩ := Env.install (finite g p) vb (index (by decide : 8 < 20)) R.domainOld
  obtain ⟨e,ve,oe,te⟩ := Env.install (finite g p) vc (index (by decide : 16 < 20)) R.recordOld
  rw [firstNum,lowerNum,graphNum]
  refine ⟨e,ve,?_,?_,(oe _ (distinctNum (by decide)) _).mp tc,te⟩
  · exact (oe _ (distinctNum (by decide)) _).mp
      ((oc _ (distinctNum (by decide)) _).mp ((ob _ (distinctNum (by decide)) _).mp
        (ta _ (index (by decide)))))
  exact (oe _ (distinctNum (by decide)) _).mp ((oc _ (distinctNum (by decide)) _).mp tb)

theorem seedAt (R : Apparatus L g p D f) (base : le (num 20) d)
    (len : le (add (stage D 20) n) l) :
    ∃ w o : Site L (finite g p) d, Pinned.Step n w o ∧
      lt (num 3) w.point.time ∧ Seed R w := by
  obtain ⟨a,va,q₀,q₁,q₂,q₃⟩ := assemble R base
  have ready : Inside L (Env.slots (finite g p) d) n (stage D 20) (num 0) a := by
    refine ⟨len,Row.zero T R.margin.low,?_,?_⟩
    · have b := (L.front _ len).top
      rw [T.atZero (le_of_lt b)]
      exact b
    rw [T.atZero (le_of_lt ((L.front _ R.limit).bound (zero_le _)))]
    exact va
  obtain ⟨w,o,e,eq⟩ := windowPoints ready
  obtain ⟨time,row⟩ := pair_inj eq
  obtain ⟨src,arg⟩ := pair_inj row
  refine ⟨w,o,e,by rw [time]; exact R.above,?_⟩
  unfold Seed SlotAt
  rw [time,arg,src,P.unit (oldOk g R.sourceOld),P.unit (oldOk g R.domainOld),
    P.unit (oldOk g R.recordOld)]
  exact ⟨le_refl _,q₀,q₁,q₂,q₃⟩

#print axioms seedAt
end LTF.TOPJOIN
