import LTF.F.Visits
import LTF.A.InstanceTotal
import LTF.H.Length

/-! Numeral traces and assignment layout at arbitrary internal lengths. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint.Decode
open LTF.D.Internal.Supply (slots trial trial3 trial4 trial5 pad)

variable {M : Type} [Ops M] [IsPA M]

local macro "list_def" : tactic =>
  `(tactic| repeat' first
    | apply H.dp_drops
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex)

theorem zeros (a t : M) : ∃ z, Drops z t a ∧ ∀ j, lt j t → Gets z j (num 0) := by
  let P := fun k => ∃ z, Drops z k a ∧ ∀ j, lt j k → Gets z j (num 0)
  have dp : Definable P := by
    unfold P Definable Gets
    list_def
  apply induction_on t dp
  · exact ⟨a,drops_start a,fun j h => (not_lt_zero j h).elim⟩
  · intro k hk
    obtain ⟨z,hd,hg⟩ := hk
    refine ⟨pair (num 0) z,drops_next _ hd,?_⟩
    intro j hj
    rcases zero_or_succ j with rfl | ⟨q,rfl⟩
    · exact gets_first _ _
    · exact gets_next _ (hg q (lt_of_lt_of_le (lt_succ_self q) (lt_succ.mp hj)))

theorem numbers (x : M) : ∃ h, ChainAt h x ∧ Gets h x x := by
  let P := fun k : M => ∀ b : M, ∃ h, ∀ j, lt j (S k) → Gets h j (add b j)
  have dp : Definable P := by
    unfold P Definable Gets S
    list_def
  have allRows : P x := by
    apply induction_on x dp
    · intro b
      refine ⟨pair b (num 0),?_⟩
      intro j hj
      have e : j = num 0 := (lt_succ.mp hj).resolve_left (not_lt_zero j)
      rw [e,add_zero]
      exact gets_first _ _
    · intro k ih b
      obtain ⟨h,hg⟩ := ih (S b)
      refine ⟨pair b h,?_⟩
      intro j hj
      rcases zero_or_succ j with rfl | ⟨q,rfl⟩
      · rw [add_zero]
        exact gets_first _ _
      · rw [add_succ,← succ_add]
        exact gets_next _ (hg q (lt_of_lt_of_le (lt_succ_self q) (lt_succ.mp hj)))
  obtain ⟨h,hg⟩ := allRows (num 0)
  have atJ (j : M) (hj : lt j (S x)) : Gets h j j := by
    have g := hg j hj
    rw [zero_add] at g
    exact g
  refine ⟨h,⟨atJ _ (zero_lt_succ _),?_⟩,atJ _ (lt_succ_self _)⟩
  intro i hi y hy
  rw [gets_unique hy (atJ i (lt_succ.mpr (.inl hi)))]
  exact atJ _ (succ_lt_succ hi)

theorem dropsThen {z t a l b : M} (h : Drops z t a) (g : Drops a l b) :
    Drops z (add l t) b := by
  have da := drops_def a
  have dz := drops_def z
  let P := fun j => ∀ w, Drops a j w → Drops z (add j t) w
  have dp : Definable P := by
    unfold P
    definable
  suffices f : P l from f b g
  apply induction_on l dp
  · intro w hw
    rw [zero_add,drops_zero.mp hw]
    exact h
  · intro j ih w hw
    obtain ⟨x,_,_,_,_,hd⟩ := drops_pair.mp hw
    have old := ih _ hd
    have bx : le (pair x w) z := lt_succ.mp old.2.1
    have bj := lt_of_lt_of_le (lt_add_of_pos_right (add j t) (pair_pos x w)) (drops_budget old)
    rw [succ_add]
    exact drops_step bj (lt_of_lt_of_le (fst_lt_pair x w) bx)
      (lt_of_lt_of_le (snd_lt_pair x w) bx) bx old

theorem firstColumn (ρ : Fin 3 → M) (r i : M) (hf : sat (ext r (ext i ρ)) failed) :
    ∃ η : Fin 33 → M, sat η slots.checked ∧ η 31 = r ∧ η 32 = i ∧ lt (num 0) (η 23) := by
  have p : sat (ext r (ext i ρ)) trial5 := ((sat_and ..).mp hf).1
  rw [trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub,trial] at p
  obtain ⟨η,hη,e⟩ := unpack 2 31 slots.checked _ p
  have fit := ((sat_and ..).mp ((sat_and ..).mp hη).2).1
  obtain ⟨v,hv⟩ := (sat_ex ..).mp fit
  have bound : lt v (η 23) := ((sat_and ..).mp hv).2
  exact ⟨η,hη,e 0,e 1,lt_of_le_of_lt (zero_le v) bound⟩

theorem assembleDigits (ρ : Fin 3 → M) (r i z t l : M)
    (ha : Drops (ρ 1) l (num 0)) (hz : Drops z t (ρ 1))
    (small : ∀ j, lt j t → ∀ v, Gets z j v → ∃ η : Fin 33 → M, sat η slots.checked ∧
      η 31 = r ∧ η 32 = i ∧ lt v (η 23)) :
    ∀ j, Assembled (ext z (ext r (ext i ρ))) t j := by
  intro j
  refine ⟨fun _ => ⟨ρ 1,l,hz,ha,ha⟩,?_,small j⟩
  intro c hc x hx
  have eq : c = ρ 1 := drops_unique hc hz
  obtain ⟨h,hh,he⟩ := numbers x
  subst c
  exact ⟨x,h,hx,hh,he⟩

theorem zeroAssembly (ρ : Fin 3 → M) (r i : M) (ha : sat ρ I.datum.accepted)
    (hf : sat (ext r (ext i ρ)) failed) :
    ∃ t m z, ρ 2 = pair t m ∧ Drops z t (ρ 1) ∧
      (∀ j, lt j t → Gets z j (num 0)) ∧
      ∀ j, Assembled (ext z (ext r (ext i ρ))) t j := by
  have shape : sat ρ (A.Outer.shape (.var 2) (.var 1)) := ((sat_and ..).mp ha).1
  obtain ⟨l,hl,hb⟩ := (sat_shape ..).mp shape
  obtain ⟨t,_,m,_,eq,_⟩ := Grammar.formed_iff.mp hb
  obtain ⟨η,hη,hr,hi,h0⟩ := firstColumn ρ r i hf
  obtain ⟨z,hz,hg⟩ := zeros (ρ 1) t
  refine ⟨t,m,z,eq,hz,hg,assembleDigits ρ r i z t l hl hz ?_⟩
  intro j hj v hv
  rw [gets_unique hv (hg j hj)]
  exact ⟨η,hη,hr,hi,h0⟩

#print axioms zeroAssembly
#print axioms dropsThen
end LTF.F.Live
