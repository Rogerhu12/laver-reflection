import LTF.H.Extend
import LTF.H.Length

/-! # Writing drops and evaluated terms

The base is chosen after the assignment and the evaluation cutoff.
All three-field rows fit in a single base. No external bound on the
number of rows is used. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

structure Room (B D : M) : Prop where
  base : lt (num 1) B
  triple : ∀ {k : Nat} {x y z : M}, k < 3 → lt x D → lt y D →
    (lt z D ∨ z = num 0 ∨ z = num 1) → lt (pack k [x,y,z]) B

variable [IsPA M] {B D a t v n c i : M}

theorem room (b a D : M) (ha : lt a D) :
    ∃ B, Room B D ∧ lt (pack 3 [b,a]) B := by
  let C := add (add D b) (num 4)
  have top : lt (num 3) C := lt_of_lt_of_le (num_lt.mpr (by decide : 3 < 4)) (le_add_left _ _)
  have h1 : lt (num 1) C := lt_trans (num_lt.mpr (by decide)) top
  have h0 : lt (num 0) C := lt_trans zero_lt_one h1
  have big : lt (add D b) C := lt_add_of_pos_right _ (num_lt.mpr (by decide))
  have d : lt D C := lt_of_le_of_lt (le_add_right ..) big
  have e : lt b C := lt_of_le_of_lt (le_add_left ..) big
  refine ⟨pair C (pair C (pair C (pair C C))), ⟨lt_trans h1 (fst_lt_pair ..), ?_⟩, ?_⟩
  · intro k x y z hk hx hy hz
    have zc : lt z C := by
      rcases hz with hz | rfl | rfl
      · exact lt_trans hz d
      · exact h0
      · exact h1
    exact pair_lt_pair (lt_trans (num_lt.mpr hk) top)
      (pair_lt_pair (lt_trans hx d) (pair_lt_pair (lt_trans hy d) (pair_lt_pair zc h0)))
  · exact pair_lt_pair top (pair_lt_pair e (pair_lt_pair (lt_trans ha d) (pair_pos ..)))

/-- The list code in the first field of a drop row shrinks at each reference. -/
theorem advance {x : M} (h : Drops a i (pair x t)) : Drops a (S i) t := by
  obtain ⟨l,len⟩ := length_exists a
  have le := lt_succ.mp h.2.1
  exact drops_step (lt_of_lt_of_le (index_lt len h) (lt_succ.mp len.1))
    (lt_of_lt_of_le (fst_lt_pair ..) le) (lt_of_lt_of_le (snd_lt_pair ..) le) le h

private theorem uncons (h : Drops a (S i) t) : ∃ x b, a = pair x b ∧ Drops b i t := by
  let P := fun j => ∀ z, Drops a (S j) z → ∃ x b, a = pair x b ∧ Drops b j z
  have dp : Definable P := by
    unfold Definable P S
    repeat' first
      | apply dp_drops | apply dp_all | apply dp_imp | apply dp_ex | apply dp_and | apply dp_eq
      | apply dt_var | apply dt_const | apply dt_pair | apply dt_add
  suffices s : P i from s t h
  apply induction_on i dp
  · intro z hz
    obtain ⟨x,_,_,_,_,d⟩ := drops_pair.mp hz
    exact ⟨x,z,(drops_zero.mp d).symm,drops_start _⟩
  · intro j ih z hz
    obtain ⟨x,_,_,_,_,d⟩ := drops_pair.mp hz
    obtain ⟨u,b,eq,old⟩ := ih _ d
    exact ⟨u,b,eq,advance old⟩

theorem Saturated.drop (sat : Saturated B c n) (fit : Room B D)
    (ha : lt a D) (h : Drops a i t) : Seen B c n 0 [a,i,t] := by
  let P := fun j => ∀ b, lt b D → ∀ z, Drops b j z → Seen B c n 0 [b,j,z]
  have dp : Definable P := by
    unfold Definable P Seen pack
    simp only [List.foldr]
    have dd := digit_def B c
    repeat' first
      | apply dp_drops | apply app₂ dd
      | apply dp_all | apply dp_imp | apply dp_ex | apply dp_and | apply dp_lt
      | apply dt_var | apply dt_const | apply dt_pair
  suffices s : P i from s a ha t h
  apply induction_on i dp
  · intro b hb z hz
    obtain rfl := drops_zero.mp hz
    exact sat _ (fit.triple (by decide : 0 < 3) hb (lt_of_le_of_lt (zero_le _) hb) (.inl hb))
      (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩)
  · intro j ih b hb z hz
    obtain ⟨x,y,rfl,d⟩ := uncons hz
    have hS := lt_of_le_of_lt (lt_succ.mp hz.1) hb
    have hz' := lt_of_le_of_lt (lt_succ.mp hz.2.1) hb
    exact sat _ (fit.triple (by decide : 0 < 3) hb hS (.inl hz'))
      (.inl ⟨_,_,_,rfl,.inr ⟨x,y,j,rfl,rfl,ih y (lt_trans (snd_lt_pair ..) hb) z d⟩⟩)

theorem Saturated.term (sat : Saturated B c n) (fit : Room B D)
    (ha : lt a D) (h : TB D t a v) : Seen B c n 1 [a,t,v] := by
  let P := fun x => ∀ z, TB D x a z → Seen B c n 1 [a,x,z]
  have dp : Definable P := by
    unfold Definable P Seen pack
    simp only [List.foldr]
    have dd := digit_def B c
    repeat' first
      | apply dp_tb | apply app₂ dd
      | apply dp_all | apply dp_imp | apply dp_ex | apply dp_and | apply dp_lt
      | apply dt_var | apply dt_const | apply dt_pair
  suffices s : P t from s v h
  apply strong_induction_on t dp
  intro r ih z hz
  refine sat _ (fit.triple (by decide : 1 < 3) ha hz.1 (.inl hz.2.1))
    (.inr (.inl ⟨a,r,z,rfl,?_⟩))
  obtain ⟨x,_,y,_,u,_,w,_,st⟩ := tb_last hz
  rcases st with zero | ⟨hv,b,_,hd⟩ | ⟨hx,⟨rfl,rfl⟩ | ⟨hy,op⟩⟩
  · exact .inr (.inl zero)
  · exact .inl ⟨x,hv,b,sat.drop fit ha hd⟩
  · exact .inr (.inr (.inl ⟨x,u,rfl,ih _ (node_left ..) _ hx,rfl⟩))
  · have xl : lt x r := by
      rcases op with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact node_left ..
    have yl : lt y r := by
      rcases op with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact node_right ..
    exact .inr (.inr (.inr ⟨x,y,u,w,ih _ xl _ hx,ih _ yl _ hy,op⟩))

end LTF.H
