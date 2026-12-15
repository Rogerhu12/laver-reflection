import LTF.GROWTH.Small.Induction
import LTF.A.TapeDigits
import LTF.E.Arrival

/-! Ordinary internally finite lists, with a base large enough for the
entries in this list. The base is allowed to change on extension. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
variable {R : M → M → Prop} {F : M → M}

theorem readDef (p : lt (num 0) b) (z : M) :
    Definable₂ (fun i x => Arrival.dig b z i = x) := by
  have e : (fun i x => Arrival.dig b z i = x) = Digit b z := by
    funext i x
    exact propext ⟨by rintro rfl; exact Arrival.digit p _ _,Arrival.dig_eq⟩
  rw [e]
  unfold Digit S
  definable

theorem putLast (p : lt (num 1) b) (l : lt z (pow b n)) (h : lt x b) :
    ∃ w, lt w (pow b (S n)) ∧ Digit b w n x ∧
      ∀ i, lt i n → ∀ y, Digit b z i y → Digit b w i y := by
  obtain ⟨v,one⟩ := Sequence.single h
  obtain ⟨w,q,lo,hi⟩ := Sequence.append p l v
  refine ⟨w,q,?_,lo⟩
  have last : Digit b w (add n (num 0)) x := hi _ _ one
  rwa [add_zero] at last

theorem record (p : lt (num 1) b) (d : Definable₂ R)
    (ok : ∀ i, lt i n → ∃ x, lt x b ∧ R i x) :
    ∃ w, lt w (pow b n) ∧ ∀ i, lt i n → ∃ x, Digit b w i x ∧ R i x := by
  let A := fun m => ∃ w, lt w (pow b m) ∧ ∀ i, lt i m → ∃ x, Digit b w i x ∧ R i x
  have df : Definable A := by unfold A Digit S; definable
  apply reach df _ _ (le_refl n)
  · exact ⟨num 0,pow_pos (lt_trans zero_lt_one p) _,fun i h => (not_lt_zero i h).elim⟩
  intro m l ih
  obtain ⟨z,h,f⟩ := ih
  obtain ⟨x,q,r⟩ := ok m l
  obtain ⟨w,u,v,g⟩ := putLast p h q
  refine ⟨w,u,fun i e => ?_⟩
  rcases lt_succ.mp e with a|rfl
  · obtain ⟨y,c,t⟩ := f i a
    exact ⟨y,g i a y c,t⟩
  exact ⟨x,v,r⟩

theorem recordFn (p : lt (num 1) b) (d : Definable₂ (fun i x => F i = x))
    (q : ∀ i, le i n → lt (F i) b) :
    ∃ w, lt w (pow b (S n)) ∧ ∀ i, le i n → Digit b w i (F i) := by
  obtain ⟨w,h,f⟩ := record (n := S n) p d (fun i l => ⟨_,q i (lt_succ.mp l),rfl⟩)
  refine ⟨w,h,fun i l => ?_⟩
  obtain ⟨_,v,rfl⟩ := f i (lt_succ.mpr l)
  exact v

/-- An internal interval, including its two endpoints. -/
def Trail (R : M → M → Prop) (n x y : M) :=
  ∃ b z, lt (num 1) b ∧ lt z (pow b (S n)) ∧
    Digit b z (num 0) x ∧ Digit b z n y ∧
    ∀ i, lt i n → ∃ u v, Digit b z i u ∧ Digit b z (S i) v ∧ R u v

namespace Trail

theorem stream (h : Trail R n x y) : ∃ F : M → M,
    Definable₂ (fun i v => F i = v) ∧ F (num 0) = x ∧ F n = y ∧
      ∀ i, lt i n → R (F i) (F (S i)) := by
  obtain ⟨b,z,p,_,a,e,g⟩ := h
  refine ⟨Arrival.dig b z,readDef (lt_trans zero_lt_one p) z,
    Arrival.dig_eq a,Arrival.dig_eq e,fun i l => ?_⟩
  obtain ⟨u,v,du,dv,q⟩ := g i l
  rwa [Arrival.dig_eq du,Arrival.dig_eq dv]

theorem nil (R : M → M → Prop) (x : M) : Trail R (num 0) x x := by
  have u := lt_trans (lt_succ_self x) (lt_succ_self _)
  obtain ⟨a,e⟩ := Sequence.single u
  have p : lt (num 1) (S (S x)) := by rw [numeral 0]; exact succ_lt_succ (zero_lt_succ _)
  rw [numeral 0] at a
  exact ⟨_,x,p,a,e,e,fun i l => (not_lt_zero i l).elim⟩

theorem snoc (h : Trail R n x y) (a : R y u) : Trail R (S n) x u := by
  obtain ⟨b,z,p,_,first,last,g⟩ := h
  let t := add b (S u)
  have bt : le b t := le_add_right ..
  have small : lt u t := lt_of_lt_of_le (lt_succ_self u) (le_add_left ..)
  have q := lt_trans zero_lt_one p
  obtain ⟨v,e,f⟩ := Sequence.widen (l := S n) (c := z) p bt
    (fun _ _ => ⟨_,Arrival.digit q _ _⟩)
  obtain ⟨w,l,c,d⟩ := putLast (lt_of_lt_of_le p bt) e small
  have keep : ∀ i, le i n → ∀ y, Digit b z i y → Digit t w i y :=
    fun i r y k => d i (lt_succ.mpr r) y (f i (lt_succ.mpr r) y k)
  refine ⟨t,w,lt_of_lt_of_le p bt,l,keep _ (zero_le _) _ first,c,fun i hi => ?_⟩
  rcases lt_succ.mp hi with r|rfl
  · obtain ⟨i₀,i₁,e₀,e₁,s⟩ := g i r
    exact ⟨_,_,keep _ (le_of_lt r) _ e₀,keep _ (succ_le_of_lt r) _ e₁,s⟩
  exact ⟨y,u,keep _ (le_refl _) _ last,c,a⟩

#print axioms snoc
end Trail
end LTF.GROWTH.Small
