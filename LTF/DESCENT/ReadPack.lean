import LTF.DESCENT.ReadLayout

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}

def Packed (R : M → M → Prop) (t z : M) : Prop :=
  Drops z t (num 0) ∧ ∀ i l, add l (S i) = t →
    ∃ n, Gets z i n ∧ R l n

theorem pack {R : M → M → Prop} (rd : Definable₂ R) {t : M}
    (h : ∀ i, lt i t → ∃ n, R i n) :
    ∃ z, Packed R t z := by
  let P := fun j => le j t → ∃ z, Packed R j z
  have dp : Definable P := by
    have dd : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
      unfold Definable₄ Drops DropClosed mark bit pair S
      definable
    have gd : Definable₄ (fun x y z (_ : M) => Gets x y z) := by
      unfold Definable₄ Gets Drops DropClosed mark bit pair S
      definable
    unfold Definable P Packed
    apply dp_imp
    · unfold le
      definable
    apply dp_ex
    apply dp_and
    · exact app₄ dd (dt_var 0) (dt_var 1) (dt_const _) (dt_const (num 0))
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold S
      definable
    apply dp_ex
    exact dp_and (app₄ gd (dt_var 3) (dt_var 2) (dt_var 0) (dt_const (num 0)))
      (app₂ rd (dt_var 1) (dt_var 0))
  have start : P (num 0) := by
    intro _
    refine ⟨num 0,drops_start _,?_⟩
    intro i l eq
    rw [add_succ] at eq
    exact (succ_ne_zero _ eq).elim
  have step (j : M) (ih : P j) : P (S j) := by
    intro small
    have jt := lt_of_lt_of_le (lt_succ_self j) small
    obtain ⟨z,drop,old⟩ := ih (le_of_lt jt)
    obtain ⟨n,atJ⟩ := h j jt
    refine ⟨pair n z,drops_next n drop,?_⟩
    intro i l eq
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [add_succ,add_zero] at eq
      have same := succ_inj eq
      subst l
      exact ⟨n,gets_first n z,atJ⟩
    · rw [add_succ] at eq
      obtain ⟨v,read,hd⟩ := old i l (succ_inj eq)
      exact ⟨v,gets_next n read,hd⟩
  exact induction_on t dp start step (le_refl t)

private theorem reversed {i t : M} (h : lt i t) : ∃ l, add l (S i) = t := by
  obtain ⟨l,rfl⟩ := lt_iff_add.mp h
  exact ⟨l,by rw [add_succ,add_succ,add_comm l i]⟩

theorem packSlots (C : L.Calculation A) {t g : M} (words : L.world.Words t g) :
    ∃ e, Names L A e t ∧ Layout L.world e t g := by
  let R := fun l x => L.Digit A x ∧ L.world.value g (high l) = L.world.read x
  have dr : Definable₂ R := by
    unfold Definable₂ R
    exact dp_and (app₁ (digitDef L A) (dt_var 1))
      (app₄ (slotDef L.world) (dt_const g) (dt_add (dt_var 0) (dt_const (num 3)))
        (dt_var 1) (dt_const (num 0)))
  have full : ∀ i, lt i t → ∃ x, R i x := by
    intro i hi
    obtain ⟨x,d,h⟩ := C.cover _ (words i hi)
    exact ⟨x,d,h.symm⟩
  obtain ⟨e,h,s⟩ := pack dr full
  refine ⟨e,⟨h,?_⟩,?_⟩
  · intro i hi x r
    obtain ⟨l,hl⟩ := reversed hi
    obtain ⟨y,hy,dy,_⟩ := s i l hl
    rw [gets_unique r hy]
    exact dy
  · intro i l x eq r
    obtain ⟨y,hy,_,dy⟩ := s i l eq
    rw [gets_unique r hy]
    exact dy

theorem packTuple (T : Laws A) {k u e d : M} (h : Names L A e d)
    (hu : T.U k u) (he : lt e k) : ∃ a, Drops a d (num 0) ∧ Tuple (J u) e a := by
  let R := fun l v => ∃ i x, add l (S i) = d ∧ Gets e i x ∧ J u x v
  have rd : Definable₂ R := by
    unfold Definable₂ R
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold S
      definable
    apply dp_and
    · unfold Gets
      apply dp_ex
      exact dp_and (dp_lt (dt_var 0) (dt_const e))
        (H.dp_drops (dt_const e) (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
    exact dp_bit (dt_const u) (dt_pair (dt_var 0) (dt_var 3))
  have full : ∀ l, lt l d → ∃ v, R l v := by
    intro l hl
    obtain ⟨i,eq⟩ := lt_iff_add.mp hl
    have il : lt i d := by
      rw [eq]
      exact lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i))
    obtain ⟨x,hx⟩ := get_of_drop h.1 il
    obtain ⟨v,hv⟩ := T.total k u hu x (lt_trans (hitsBelow hx) he) (h.2 _ il _ hx).1
    exact ⟨v,i,x,eq.symm,hx,hv⟩
  obtain ⟨a,ha,r⟩ := pack rd full
  refine ⟨a,ha,d,h.1,ha,?_⟩
  intro i hi x v hx hv
  obtain ⟨l,hl⟩ := reversed hi
  obtain ⟨n,hn,j,y,hj,hy,hyv⟩ := r i l hl
  have eq : j = i := succ_inj (add_left_cancel (hj.trans hl.symm))
  subst j
  rw [gets_unique hx hy,gets_unique hv hn]
  exact hyv

structure Bridge {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) extends Laws A where
  arith : L.Calculation A

namespace Bridge
variable (T : Bridge L A)

def Eventually (P : M → M → Prop) : Prop := ∃ b, ∀ k u, lt b k → T.U k u → P k u

theorem above (x : M) : T.Eventually (fun k _ => lt x k) :=
  ⟨x,fun _ _ h _ => h⟩

theorem join {P Q : M → M → Prop} (h : T.Eventually P) (g : T.Eventually Q) :
    T.Eventually (fun k u => P k u ∧ Q k u) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,g⟩ := g
  exact ⟨add x y, fun k u hk hu =>
    ⟨h k u (lt_of_le_of_lt (le_add_right _ _) hk) hu,
      g k u (lt_of_le_of_lt (le_add_left _ _) hk) hu⟩⟩

theorem lift {P Q : M → M → Prop} (h : T.Eventually P)
    (f : ∀ k u, T.U k u → P k u → Q k u) : T.Eventually Q := by
  obtain ⟨x,h⟩ := h
  exact ⟨x,fun k u hk hu => f k u hu (h k u hk hu)⟩

theorem pick {P : M → M → Prop} (h : T.Eventually P) : ∃ k u, T.U k u ∧ P k u := by
  obtain ⟨x,h⟩ := h
  obtain ⟨k,u,hk,hu⟩ := T.late x
  exact ⟨k,u,hu,h k u hk hu⟩

theorem actual {e d : M} (h : Names L A e d) :
    T.Eventually (fun _ u => ∃ a, Drops a d (num 0) ∧ Tuple (J u) e a) :=
  T.lift (T.above e) fun _ _ hu he => packTuple T.toLaws h hu he

theorem holds {e d : M} (h : Names L A e d) (c : M) :
    T.Eventually (fun _ u => ∀ a, Tuple (J u) e a → (T.F c e ↔ Holds c a)) := by
  apply T.lift (T.join (T.above c) (T.above e))
  rintro k u hu ⟨hc,he⟩ a ha
  exact T.truth k u hu c e hc he a ha ⟨d,h.1,fun i hi x hx => (h.2 i hi x hx).1⟩

end Bridge
#print axioms packSlots
#print axioms packTuple
end LTF.DESCENT.Readout
