import LTF.TOP3.OrbitSeries
import LTF.TOP3.OrbitReject
import LTF.TOP3.TrialBand

/-! Recover the whole series from the particular trial in the original
selected context. The same row also moves every coordinate of every
consecutive pair through the internally specified height. -/
namespace LTF.TOP3.Command
open Laver.Arith
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Digit ColumnM sat_read sat_below sat_action
  sat_fixes sat_adjacent sat_column edge_gap table_of_check)
open LTF.D.Internal.Supply (slots trial5 trial4 trial3 trial pad chain moved radix usable)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X : M}

structure Synced (T : Table s t) (h H l X p : M) : Prop extends Chain T h H l X where
  fixed : Row T h p
  shift : ∀ i, lt i l → ∀ j, le j H →
    T.action p (track s H X i j) = track s H X (S i) j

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

noncomputable def actual (η : Fin 33 → M) (ok : sat η slots.checked) : Table (η 26) (η 25) :=
  (table_of_check η slots ok).table

theorem checked (η : Fin 33 → M) (ok : sat η slots.checked) :
    lt (η 32) (η 27) ∧ Synced (actual η ok) (S (η 21)) (η 27) (S (η 32)) (η 29) (η 20) := by
  have all := (sat_and ..).mp ok
  have facts := ((sat_and ..).mp all.1).2
  simp only [LTF.D.Internal.Supply.Fields.facts,sat_and] at facts
  have cells := (sat_and ..).mp ((sat_and ..).mp all.2).2
  have left := ((sat_and ..).mp ((sat_and ..).mp cells.1).1)
  have jmp := (sat_and ..).mp ((sat_and ..).mp cells.2).1
  have vals := (sat_and ..).mp ((sat_and ..).mp jmp.2).2
  have fix := (sat_fixes ..).mp vals.1
  have lt' : lt (η 21) (η 19) := left.1
  have high : lt (η 32) (η 27) := facts.1.2.1
  have pos := lt_of_le_of_lt (zero_le _) high
  have endAt := (sat_read ..).mp facts.2.2.1.2.1
  have a := origin η (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M slots.B slots.X
    endAt facts.2.2.2.2.2.1
  have loop := stepAt η (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M slots.w.P slots.X
    (actual η ok) pos a jmp.1 facts.2.2.2.2.2.2
  refine ⟨high,⟨pos,a,fun i b => (loop i b).1⟩,⟨jmp.1,?_⟩,fun i b => (loop i b).2⟩
  intro j hj
  exact (((actual η ok).graph jmp.1 _ _).mp (fix _ (lt_of_lt_of_le hj (succ_le_of_lt lt')))).2.2

theorem original {ρ : Fin 8 → M} (ctx : SatCtx ρ H6.Pieces.selected) :
    ∃ η : Fin 33 → M, ∃ ok : sat η slots.checked,
      η 31 = ρ 3 ∧ η 32 = ρ 4 ∧ lt (ρ 4) (η 27) ∧
        Synced (actual η ok) (S (η 21)) (η 27) (S (ρ 4)) (η 29) (η 20) := by
  have h := soundCtx H6.Pieces.trial ρ ctx
  change sat ρ trial5.lift.lift.lift at h
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,
    trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub,trial] at h
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ h
  have count : η 32 = ρ 4 := e 1
  refine ⟨η,ok,e 0,count,?_⟩
  rw [← count]
  exact checked η ok

#print axioms original
end LTF.TOP3.Command
