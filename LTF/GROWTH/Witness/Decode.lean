import LTF.GROWTH.Trial
import LTF.TOP3.OrbitTrial
import LTF.SUPPLY.NumericTrial

/-! Recover the synchronized action from the growth trial. As in
OrbitTrial, only the end digit of the base column and the two
chain predicates enter the proof. The first row can be arbitrary. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open Laver.Arith
open LTF.E.Coded.PAQuery (sat_read sat_below sat_action sat_fixes sat_adjacent
  sat_column edge_gap)
open LTF.D.Internal.Supply (slots chain moved radix usable tableOK)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X : M}

private theorem origin {n : Nat} (ρ : Fin n → M) (l H s t B X : Term n)
    {y : M}
    (endAt : Digit (val ρ s) (val ρ B) (val ρ H) y)
    (u : sat ρ (usable l H s t B X)) :
    ∀ i, le i (val ρ l) → ∃ b, Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) i b ∧
      ColumnM (val ρ H) (val ρ s) b ∧ le (S y) (read (val ρ s) b (num 0)) := by
  intro i hi
  rw [usable,sat_below] at u
  obtain ⟨b,yes⟩ := (sat_ex ..).mp (u i (lt_succ.mpr hi))
  obtain ⟨bl,rest⟩ := (sat_and ..).mp yes
  obtain ⟨good,edge⟩ := (sat_and ..).mp rest
  have db := (sat_read ..).mp bl
  have a := (sat_column ..).mp good
  obtain ⟨x,z,dx,dz,gap⟩ := edge_gap _ _ _ _ _ _ edge
  simp only [radix,Laver.Arith.next,val_lift,val] at db a dx dz
  change Digit (val ρ s) b (num 0) z at dz
  rw [dx.unique endAt] at gap
  exact ⟨b,db,a,by rw [read_eq dz]; exact succ_le_of_lt gap⟩

private theorem stepAt {n : Nat} (ρ : Fin n → M) (l H s t p X : Term n)
    (T : Table (val ρ s) (val ρ t)) (hi : lt (num 0) (val ρ H))
    (a : ∀ i, le i (val ρ l) → ∃ b, Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) i b ∧
      ColumnM (val ρ H) (val ρ s) b ∧ le h (read (val ρ s) b (num 0)))
    (small : lt (val ρ p) (pow (num 2) (val ρ s)))
    (path : sat ρ (chain l H s t p X)) (i : M) (b : lt i (val ρ l)) :
    let C := track (val ρ s) (val ρ H) (val ρ X)
    Edge T h (val ρ H) (C i) (C (S i)) ∧
      ∀ j, le j (val ρ H) → T.action (val ρ p) (C i j) = C (S i) j := by
  rw [chain,sat_below] at path
  obtain ⟨u,v,du,dv,ok⟩ := (sat_adjacent ..).mp (path i b)
  rw [moved,sat_and,sat_below] at ok
  obtain ⟨edge,move⟩ := ok
  simp only [radix,Laver.Arith.next,val_lift,val] at du dv move
  change Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) i u at du
  change Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) (S i) v at dv
  obtain ⟨p₀,d₀,c₀,h₀⟩ := a i (le_of_lt b)
  obtain ⟨p₁,d₁,c₁,h₁⟩ := a _ (succ_le_of_lt b)
  have xu := d₀.unique du
  have xv := d₁.unique dv
  subst p₀
  subst p₁
  have f := saved hi c₀
  have g := saved hi c₁
  dsimp only [track,block]
  rw [read_eq du,read_eq dv]
  constructor
  · have z := (satEdge ..).mp edge
    simp only [val_lift,val,ext_zero] at z
    exact (decodeEdge T (makeFront c₀ f h₀) (makeFront c₁ g h₁) f g).mp z
  intro j hj
  have y := move j (lt_succ.mpr hj)
  simp only [LTF.D.Internal.hitF,sat_ex,sat_and,sat_read,sat_action,val_lift,val,ext_zero] at y
  obtain ⟨x,z,dx,dz,hit⟩ := y
  change Digit (val ρ s) u j x at dx
  change Digit (val ρ s) v j z at dz
  rw [read_eq dx,read_eq dz]
  exact ((T.graph small _ _).mp hit).2.2

noncomputable def table (t : TOP3.Trial.Table s X) : Table s X := by
  unfold TOP3.Trial.Table at t
  simp only [tableOK,sat_and] at t
  exact (E.Coded.PAQuery.Checked.sat_cert (ext X (ext s Fin.elim0))
    (.var 1) (.var 0) t.2.1 t.2.2.2).table

structure Decoded (η : Fin 33 → M) (l : M) where
  T : Table (η 26) (η 25)
  sync : Synced T (S (η 21)) (η 27) l (η 29) (η 20)
  high : le l (η 27)
  budget : lt (η 27) (S (η 21))
  head : track (η 26) (η 27) (η 29) (num 0) (num 0) = η 23

theorem decode {η : Fin 33 → M} (r : Trial.Realizes η l) : Nonempty (Decoded η l) := by
  obtain ⟨rfl,six,high,_,tab,_,endAt,first,orb,used,steps,result⟩ := r
  let T := table tab
  have pos := lt_trans (num_lt.mpr (by decide : 0 < 5)) six
  have cells := ((sat_and ..).mp result).2
  have jump := (sat_and ..).mp ((sat_and ..).mp cells).2
  have sends := (sat_and ..).mp jump.1
  have fix := (sat_fixes ..).mp ((sat_and ..).mp sends.2).1
  have a := origin η (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M slots.B slots.X
    endAt used
  have loop := stepAt η (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M slots.w.P slots.X
    T pos a sends.1 steps
  have row : Row T (S (η 21)) (η 20) :=
    ⟨sends.1,fun j hj => ((T.graph sends.1 _ _).mp (fix _ hj)).2.2⟩
  have bound : le (η 27) (η 21) := SUPPLY.Numeric.columnBound η (.var 27) (.var 26)
    (.var 28) ((sat_column ..).mpr orb.1) (η 27) (η 21) (le_refl _) endAt
  have hd : Digit (η 26) (η 24) (num 0) (η 23) :=
    (sat_read ..).mp ((sat_and ..).mp jump.2).1
  refine ⟨T,⟨⟨pos,a,fun i b => (loop i b).1⟩,row,fun i b => (loop i b).2⟩,
    high,lt_succ.mpr bound,?_⟩
  unfold track block
  rw [read_eq first,read_eq hd]

#print axioms decode
end LTF.GROWTH.Witness
