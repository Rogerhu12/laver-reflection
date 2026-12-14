import LTF.TOP3.FullLimit

/-! The old limit is an inductive set on the saturated table.
The witness is uniform over the challenges for successor closure. -/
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


open Names (omega beta inductiveSet)
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem fullInfinityCode (p₁ : lt (num 1) h) (hc : lt (inductiveSet i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 17) (inductiveSet i j k r) := by
  apply validAt
  intro w z step
  obtain ⟨u,hit,a⟩ := installOld (x := omega M) w (exLow hc).1
    ⟨w.front.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le p₁ w.front.start)⟩
  apply logic.exLater (k := 15) hc step hit
  intro y e
  obtain ⟨q,m,t⟩ := Frame.parts (i := 13) (j := 2) e
  have l := (exLow hc).2
  apply logic.andYes l t
  · obtain ⟨o,u₀,u₁⟩ := Frame.parts (i := 6) (j := 7) m
    exact (verdict c g p v hi _).pos.stable u₁
      (fullBase tbl logic (lt_trans zero_lt_one p₁) (conjLow l).1 ij jr a u₀)
  exact fullClosure tbl logic p₁ (conjLow l).2 ij ik jk jr kr a m

theorem fullInfinity (p₁ : lt (num 1) h) (hc : lt (num B.ZAx.infinity.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 17) (num B.ZAx.infinity.form.code) := by
  have eq : (num B.ZAx.infinity.form.code : M) =
      inductiveSet (num 6) (num 4) (num 5) (num 7) := H6.Free.Infinity.label
  rw [eq] at hc ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  apply fullInfinityCode tbl logic p₁ hc <;> exact ne (by decide)

#print axioms fullInfinity
end LTF.TOP3.Command.Heredity.Expiry