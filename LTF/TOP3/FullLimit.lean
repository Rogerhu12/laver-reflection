import LTF.TOP3.FullSuccessor

/-! Given any member of the old limit after transport, choose
the canonical successor at the next time. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


open Names (omega beta nextPoint closure holds)
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem fullNext (pos : lt (num 0) h)
    (hc : lt (nextPoint i j k r) d) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : atOld w i (omega M)) (b : atNumber w j n)
    (e : Point.Step (num 11) w o) :
    (verdict c g p v hi (nextPoint i j k r)).pos o := by
  change (Point.frame c.series (Env.slots (finite g p) d)).Step (num 11) w o at e
  obtain ⟨w',e₁,e₂⟩ := Frame.parts (i := 1) (j := 10) e
  have h₀ := (Names.betaNext b.1.2).1
  have m := succ_le_of_lt ((Point.forward e₁ zero_lt_one).before (zero_le _) (zero_le _))
  obtain ⟨u,hit,c₀⟩ := installOld (x := beta (S n)) w' (exLow hc).1
    ⟨w'.front.bound (zero_le _),h₀.mono m m⟩
  apply logic.exLater (k := 8) hc e₂ hit
  intro y step
  obtain ⟨q,f,t⟩ := Frame.parts (i := 6) (j := 2) step
  have l := (exLow hc).2
  apply logic.andYes l t
  · exact quantSuccessor tbl logic pos (conjLow l).1 jr kr ((b.later e₁).edit hit jk) c₀ f
  exact readOld tbl hi (conjLow l).2 (c₀.later f) (((a.later e₁).edit hit ik).later f)
    (Names.memOmega.mpr ⟨_,rfl⟩)

theorem fullClosure (p₁ : lt (num 1) h) (hc : lt (closure i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : atOld w i (omega M)) (e : Point.Step (num 13) w o) :
    (verdict c g p v hi (closure i j k r)).pos o := by
  let D := atFixed c g p d i (omega M) (fun _ m t => Names.omegaPush p₁ m t)
  apply logic.allYes (k := 12) (D := D) hc e a
  intro w u z step own hit
  have old := (show atOld w i _ from own).edit hit ij
  have l := subLow hc
  rw [numeral 11] at step
  apply (logic.imp l).abstracted (P := D) _ step old
  rintro v' z' path ⟨m,inSet,no⟩
  have q : atOld v' i (omega M) := m
  obtain ⟨n,r⟩ := numberAt tbl hi (argL l) q inSet
  have yes := fullNext tbl logic (lt_trans zero_lt_one p₁) (argR l) ik jk jr kr q r path
  exact (verdict c g p v hi _).reject.clash yes ((verdict c g p v hi _).neg.stable path no)

#print axioms fullClosure
end LTF.TOP3.Command.Heredity.Expiry