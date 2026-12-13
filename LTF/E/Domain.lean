import LTF.E.TrialInput
import LTF.A.Arithmetic

/-! Monotonicity of the cell gate along a checked trial in an arbitrary PA model.
The internal induction below ranges over the height of the column, which need not
be a standard numeral. All digit witnesses are taken from the input checks. -/
namespace LTF.E.Coded

open Laver.Arith (Term Form BForm digitF)
open LTF.A.Model
open LTF.D.Internal (readF below)
open LTF.D.Internal.Supply (Fields adjacent column edge moved usable chain radix)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {n : Nat}

namespace PAQuery

def Digit (s U i x : M) : Prop :=
  lt x s ∧ ∃ q, lt q (S U) ∧ ∃ r, lt r (pow s i) ∧
    U = add r (mul (pow s i) (add x (mul s q)))

theorem sat_read (ρ : Fin n → M) (s U i x : Term n) :
    sat ρ (readF s U i x) ↔ Digit (val ρ s) (val ρ U) (val ρ i) (val ρ x) := by
  simp only [readF, digitF, BForm.toForm, sat_and, sat_ex, sat, val, val_lift] <;> rfl

private theorem digit_definable (s U : M) : Definable₂ (Digit s U) := by
  unfold Definable₂ Digit
  definable

section
variable [IsPA M] {s U i x y : M}

private theorem block_lt {q q' r r' : M} (hr : lt r s) (h : lt q q') :
    lt (add r (mul s q)) (add r' (mul s q')) := by
  have a : lt (add r (mul s q)) (mul s (S q)) := by
    rw [mul_succ, add_comm (mul s q)]
    exact add_lt_add_right hr _
  exact lt_of_lt_of_le a (le_trans (mul_le_mul_left (succ_le_of_lt h) s) (le_add_left ..))

theorem split_unique {q q' r r' : M} (hr : lt r s) (hr' : lt r' s)
    (h : add r (mul s q) = add r' (mul s q')) : r = r' ∧ q = q' := by
  rcases lt_trichotomy q q' with u|u|u
  · have h' := block_lt (r' := r') hr u
    rw [h] at h'
    exact False.elim (lt_irrefl _ h')
  · subst q'
    exact ⟨add_right_cancel h,rfl⟩
  · have h' := block_lt (r' := r) hr' u
    rw [h] at h'
    exact False.elim (lt_irrefl _ h')

theorem Digit.unique (h : Digit s U i x) (k : Digit s U i y) : x = y := by
  obtain ⟨hx,_,_,_,hr,e⟩ := h
  obtain ⟨hy,_,_,_,ht,f⟩ := k
  exact (split_unique hx hy (split_unique hr ht (e.symm.trans f)).2).1

/-- Adjacent column entries imply monotonicity from the first coordinate
up to the final coordinate, using induction for a definable digit relation. -/
theorem head_le_top {H : M} (hx : Digit s U (num 0) x) (hy : Digit s U H y)
    (adj : ∀ j, lt j H → ∃ a b, Digit s U j a ∧ Digit s U (S j) b ∧ lt a b) :
    le x y := by
  let P (j : M) := le j H → ∃ a, Digit s U j a ∧ le x a
  have d : Definable P := by
    have dd := digit_definable s U
    unfold Definable P le
    definable
  have b : P (num 0) := fun _ => ⟨x,hx,le_refl x⟩
  have step (j : M) (ih : P j) : P (S j) := by
    intro h
    have hj := lt_of_lt_of_le (lt_succ_self j) h
    obtain ⟨a,ha,hxa⟩ := ih (le_of_lt hj)
    obtain ⟨u,v,hu,hv,huv⟩ := adj j hj
    rw [hu.unique ha] at huv
    exact ⟨v,hv,le_of_lt (lt_of_le_of_lt hxa huv)⟩
  obtain ⟨a,ha,hxa⟩ := induction_on H d b step (le_refl H)
  rwa [ha.unique hy] at hxa

end

theorem sat_below (ρ : Fin n → M) (t : Term n) (p : Form (n+1)) :
    sat ρ (below t p) ↔ ∀ j, lt j (val ρ t) → sat (ext j ρ) p := by
  simp only [below, sat, val, val_lift] <;> rfl

theorem sat_adjacent (ρ : Fin n → M) (s U i : Term n) (p : Form (n+2)) :
    sat ρ (adjacent s U i p) ↔ ∃ a b,
      Digit (val ρ s) (val ρ U) (val ρ i) a ∧
      Digit (val ρ s) (val ρ U) (S (val ρ i)) b ∧ sat (ext b (ext a ρ)) p := by
  simp only [adjacent, sat_ex, sat_and, sat_read, val_lift, Laver.Arith.next, val] <;> rfl

def ColumnM (H s U : M) :=
  ∀ j, lt j H → ∃ a b, Digit s U j a ∧ Digit s U (S j) b ∧ lt a b

theorem sat_column (ρ : Fin n → M) (H s U : Term n) :
    sat ρ (column H s U) ↔ ColumnM (val ρ H) (val ρ s) (val ρ U) := by
  simp only [column, sat_below, sat_adjacent, sat, val_lift, val] <;> rfl

theorem edge_gap (ρ : Fin n → M) (H s c U V : Term n)
    (h : sat ρ (edge H s c U V)) :
    ∃ a b, Digit (val ρ s) (val ρ U) (val ρ H) a ∧
      Digit (val ρ s) (val ρ V) (num 0) b ∧ lt a b := by
  unfold edge at h
  obtain ⟨u,h⟩ := (sat_ex ..).mp h
  obtain ⟨a,h⟩ := (sat_ex ..).mp h
  have q := (sat_and ..).mp ((sat_and ..).mp h).2
  obtain ⟨b,hb⟩ := (sat_ex ..).mp ((sat_and ..).mp q.2).1
  have ha := q.1
  simp only [sat_read, sat_and, val_lift, sat, val] at ha hb
  exact ⟨a,b,ha,hb⟩

def HeadM (s H X k t : M) :=
  ∃ u, Digit (pow s (S H)) X k u ∧ Digit s u (num 0) t

theorem usable_column (ρ : Fin n → M) (len H s c B X : Term n) {k : M}
    (h : sat ρ (usable len H s c B X)) (hk : lt k (S (val ρ len))) :
    ∃ u, Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) k u ∧
      ColumnM (val ρ H) (val ρ s) u := by
  rw [usable, sat_below] at h
  obtain ⟨u,hu⟩ := (sat_ex ..).mp (h k hk)
  have e := (sat_and ..).mp hu
  have hu₁ := (sat_read ..).mp e.1
  have hu₂ := (sat_column ..).mp ((sat_and ..).mp e.2).1
  simp only [radix, Laver.Arith.next, val_lift, val] at hu₁ hu₂
  exact ⟨u,hu₁,hu₂⟩

theorem chain_gap (ρ : Fin n → M) (len H s c P X : Term n) {k : M}
    (h : sat ρ (chain len H s c P X)) (hk : lt k (val ρ len)) :
    ∃ u a b, Digit (pow (val ρ s) (S (val ρ H))) (val ρ X) k u ∧
      Digit (val ρ s) u (val ρ H) a ∧
      HeadM (val ρ s) (val ρ H) (val ρ X) (S k) b ∧ lt a b := by
  rw [chain, sat_below] at h
  obtain ⟨u,v,hu,hv,q⟩ := (sat_adjacent ..).mp (h k hk)
  rw [moved, sat_and] at q
  obtain ⟨a,b,ha,hb,e⟩ := edge_gap _ _ _ _ _ _ q.1
  simp only [radix, Laver.Arith.next, val_lift, val] at hu hv ha hb
  exact ⟨u,a,b,hu,ha,⟨v,hv,hb⟩,e⟩

theorem next_head [IsPA M] (ρ : Fin n → M) (f : Fields n) {k t : M}
    (hf : sat ρ f.checked) (hk : lt k (S (val ρ f.count)))
    (ht : HeadM (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) k t) :
    ∃ t', HeadM (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) (S k) t' ∧ lt t t' := by
  rw [Fields.checked, sat_and, Fields.common, sat_and] at hf
  have h := hf.1.2
  simp only [Fields.facts, sat_and] at h
  have path := h.2.2.2.2.2
  obtain ⟨u,hu,cu⟩ := usable_column ρ _ _ _ _ _ _ path.1
    (lt_trans hk (lt_succ_self _))
  obtain ⟨v,a,b,hv,ha,hb,gap⟩ := chain_gap ρ _ _ _ _ _ _ path.2 hk
  obtain ⟨w,hw,hw'⟩ := ht
  rw [hv.unique hu] at ha
  rw [hw.unique hu] at hw'
  exact ⟨b,hb,lt_of_le_of_lt (head_le_top hw' ha cu) gap⟩

theorem HeadM.unique [IsPA M] {s H X k t u : M} (h : HeadM s H X k t)
    (g : HeadM s H X k u) : t = u := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := g
  rw [ha.unique hb] at ht
  exact ht.unique hu

theorem HeadM.bound {s H X k t : M} (h : HeadM s H X k t) : lt t s := by
  obtain ⟨_,_,h⟩ := h
  exact h.1

theorem trial_head [IsPA M] (ρ : Fin n → M) (f : Fields n) {k : M}
    (hf : sat ρ f.checked) (hk : le k (S (val ρ f.count))) :
    ∃ t, HeadM (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) k t := by
  rw [Fields.checked, sat_and, Fields.common, sat_and] at hf
  have h := hf.1.2
  simp only [Fields.facts, sat_and] at h
  have high : lt (num 5) (val ρ f.w.H) := h.1.1
  have pos := lt_of_le_of_lt (zero_le _) high
  obtain ⟨u,hu,cu⟩ := usable_column ρ _ _ _ _ _ _ h.2.2.2.2.2.1
    (lt_of_le_of_lt hk (lt_succ_self _))
  obtain ⟨t,_,ht,_⟩ := cu (num 0) pos
  exact ⟨t,u,hu,ht⟩

theorem trial_heads [IsPA M] (ρ : Fin n → M) (f : Fields n) (hf : sat ρ f.checked)
    (h : le (num 2) (S (val ρ f.count))) :
    ∃ v c, HeadM (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) (num 1) v ∧
      HeadM (val ρ f.w.s) (val ρ f.w.H) (val ρ f.X) (num 2) c ∧ lt v c := by
  have l : lt (num 1) (S (val ρ f.count)) := by
    rw [numeral 1] at h
    exact lt_of_lt_of_le (lt_succ_self _) h
  obtain ⟨v,hv⟩ := trial_head ρ f hf (le_of_lt l)
  obtain ⟨c,hc,e⟩ := next_head ρ f hf l hv
  rw [numeral 1]
  exact ⟨v,c,hv,hc,e⟩

def code (p : M) (a : Fin 6 → M) :=
  pair p (pair (a 0) (pair (a 1) (pair (a 2) (pair (a 3) (pair (a 4) (pair (a 5) (num 0)))))))

def ValidM (h t x : M) :=
  x = num 0 ∨ ∃ p a, x = code p a ∧ (¬ lt p h) ∧ lt p (a 0) ∧
    (∀ i j : Fin 6, lt (num i.val : M) (num j.val) → lt (a i) (a j)) ∧ lt (a 5) t

theorem ValidM.raise [IsPA M] {h t u x : M} (a : ValidM h t x) (e : lt t u) :
    ValidM h u x := by
  rcases a with z | ⟨p,v,c,b,g,i,l⟩
  · exact .inl z
  · exact .inr ⟨p,v,c,b,g,i,lt_trans l e⟩

open Laver.Arith.Term (var)
open D.Internal (consT)

def raise7 (t : Term n) := t.lift.lift.lift.lift.lift.lift.lift

def add7 (ρ : Fin n → M) (p : M) (a : Fin 6 → M) : Fin (n+7) → M :=
  ext (a 5) (ext (a 4) (ext (a 3) (ext (a 2) (ext (a 1) (ext (a 0) (ext p ρ))))))

theorem val_raise7 (ρ : Fin n → M) (p : M) (a : Fin 6 → M) (t : Term n) :
    val (add7 ρ p a) (raise7 t) = val ρ t := by
  simp only [add7, raise7, val_lift]

def point (n : Nat) : Term (n+7) := var ⟨6,by omega⟩

def at6 (n : Nat) (i : Fin 6) : Term (n+7) := var ⟨5-i.val,by omega⟩

theorem val_point (ρ : Fin n → M) (p : M) (a : Fin 6 → M) :
    val (add7 ρ p a) (point n) = p := rfl

theorem val_at6 (ρ : Fin n → M) (p : M) (a : Fin 6 → M) (i : Fin 6) :
    val (add7 ρ p a) (at6 n i) = a i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl

def packed7 (n : Nat) : Term (n+7) :=
  consT (point n) (consT (at6 n 0) (consT (at6 n 1) (consT (at6 n 2)
    (consT (at6 n 3) (consT (at6 n 4) (consT (at6 n 5) (.num 0)))))))

theorem val_packed7 (ρ : Fin n → M) (p : M) (a : Fin 6 → M) :
    val (add7 ρ p a) (packed7 n) = code p a := rfl

def unpack7 (x : Term n) (b : Form (n+7)) : Form n :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (.eq (raise7 x) (packed7 n)) b)))))))

theorem sat_unpack7 (ρ : Fin n → M) (x : Term n) (b : Form (n+7)) :
    sat ρ (unpack7 x b) ↔ ∃ p a, val ρ x = code p a ∧ sat (add7 ρ p a) b := by
  simp only [unpack7, sat_ex, sat_and, sat]
  constructor
  · rintro ⟨p,u,v,w,j,k,l,e,h⟩
    let a : Fin 6 → M := fun i => match i.val with
      | 0 => u
      | 1 => v
      | 2 => w
      | 3 => j
      | 4 => k
      | _ => l
    refine ⟨p,a,?_,h⟩
    change val (add7 ρ p a) (raise7 x) = val (add7 ρ p a) (packed7 n) at e
    rwa [val_raise7,val_packed7] at e
  · rintro ⟨p,a,e,h⟩
    refine ⟨p,a 0,a 1,a 2,a 3,a 4,a 5,?_,h⟩
    change val (add7 ρ p a) (raise7 x) = val (add7 ρ p a) (packed7 n)
    rw [val_raise7,val_packed7,e]

def sixF (p : Fin 6 → Form n) : Form n :=
  .and (p 0) (.and (p 1) (.and (p 2) (.and (p 3) (.and (p 4) (p 5)))))

theorem sat_sixF (ρ : Fin n → M) (p : Fin 6 → Form n) :
    sat ρ (sixF p) ↔ ∀ i, sat ρ (p i) := by
  simp only [sixF, sat_and]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩ i
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | 5 => exact f
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

def eitherF (p q : Form n) : Form n := .imp (.neg p) q

theorem sat_eitherF (ρ : Fin n → M) (p q : Form n) :
    sat ρ (eitherF p q) ↔ sat ρ p ∨ sat ρ q := by
  rw [eitherF, sat, sat, ← Classical.or_iff_not_imp_left]

theorem sat_valid (ρ : Fin n → M) (h t x : Term n) :
    sat ρ (validF' h t x) ↔ ValidM (val ρ h) (val ρ t) (val ρ x) := by
  change sat ρ (eitherF (.eq x (.num 0)) (unpack7 x
    (.and (.neg (.lt (point n) (raise7 h)))
      (.and (.lt (point n) (at6 n 0))
        (.and (sixF fun i => sixF fun j =>
          .imp (.lt (.num i.val) (.num j.val)) (.lt (at6 n i) (at6 n j)))
          (.lt (at6 n 5) (raise7 t))))))) ↔ _
  simp only [sat_eitherF, sat_unpack7, sat_and, sat_sixF, sat, val,
    val_point, val_at6, val_raise7, ValidM]

def LegalM (d : Data M) (k x y : M) :=
  ∃ b, Digit d.s d.B d.H b ∧ ∃ t, HeadM d.s d.H d.X k t ∧
    ValidM (S b) t x ∧ ValidM (S b) t y

theorem sat_legal (ρ : Fin n → M) (d : Data (Term n)) (k x y : Term n) :
    sat ρ (legal d k x y) ↔ LegalM (d.map (val ρ)) (val ρ k) (val ρ x) (val ρ y) := by
  simp only [legal, coord, headAt, colAt, Data.up, Data.map, radix,
    sat_ex, sat_and, sat_read, sat_valid, val_lift, val, Laver.Arith.next] <;> rfl

theorem legalNextM [IsPA M] (ρ : Fin n → M) (f : Fields n) (k x y : M)
    (hf : sat ρ f.checked) (hk : lt k (S (val ρ f.count)))
    (h : LegalM ((unpacked f).map (val ρ)) k x y) :
    LegalM ((unpacked f).map (val ρ)) (S k) x y := by
  obtain ⟨b,hb,t,ht,hx,hy⟩ := h
  obtain ⟨u,hu,e⟩ := next_head ρ f hf hk ht
  exact ⟨b,hb,u,hu,hx.raise e,hy.raise e⟩

end PAQuery

theorem legalNext [IsPA M] (ρ : Fin n → M) (f : Fields n) (k x y : Term n)
    (hf : sat ρ f.checked) (hk : lt (val ρ k) (S (val ρ f.count)))
    (h : sat ρ (legal (unpacked f) k x y)) :
    sat ρ (legal (unpacked f) (Laver.Arith.next k) x y) := by
  rw [PAQuery.sat_legal] at h ⊢
  exact PAQuery.legalNextM ρ f _ _ _ hf hk h

end LTF.E.Coded
