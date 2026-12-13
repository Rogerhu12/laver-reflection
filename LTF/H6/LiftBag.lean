import LTF.H6.Domain
import LTF.A.HoldsCollection

/-!
An internally finite image can be unbounded externally. We collect an
internal bound on all of its labels before applying comprehension.
The resulting minimal bit code is a bag since a bounded ordinal row
would be a row of finite ordinals and would pull back unchanged.
-/
namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M]

private theorem liftCertDef : Definable₂ (closedCert (M := M)) := by
  let p : Form 2 := .all (.imp (Code.digit (.var 2) (.var 0))
    (Code.ruleF (.var 1) (.var 2) (.var 0)))
  have e : (fun ρ : Fin 2 → M => closedCert (ρ 0) (ρ 1)) = (fun ρ => sat ρ p) := by
    funext ρ
    simp only [p,sat,Code.sat_digit,Code.sat_rule,val]
    <;> rfl
  unfold Definable₂
  rw [e]
  exact Cutoff.dp_sat p (fun ρ => ρ) dt_var

variable [IsPA M]

/-- A pointwise domain proof on all the bits suffices to certify the bag. -/
theorem lift_domain {t h : M} (n : normal t)
    (d : ∀ y, bit t y → domain y h) : domain (bag t) h := by
  let C := fun m => ∃ c, closedCert h c ∧ ∀ y, lt y m → bit t y → bit c y
  have dc : Definable C := by
    have cert := liftCertDef (M := M)
    unfold C bit pair S
    definable
  have all : C t := by
    apply induction_on t dc
    · obtain ⟨c,_,hc⟩ := finite_dom (num 0) h
      exact ⟨c,hc,fun y hy => (not_lt_zero y hy).elim⟩
    · intro i ih
      obtain ⟨c,hc,keep⟩ := ih
      by_cases hi : bit t i
      · obtain ⟨s,hs,ds⟩ := d i hi
        obtain ⟨a,ha,put⟩ := glue (h := h) (s := c) (t := s) hc ds
        refine ⟨a,ha,fun y hy hy' => ?_⟩
        rcases lt_succ.mp hy with low|rfl
        · exact put _ (.inl (keep _ low hy'))
        · exact put _ (.inr hs)
      · refine ⟨c,hc,fun y hy hy' => ?_⟩
        rcases lt_succ.mp hy with low|rfl
        · exact keep _ low hy'
        · exact (hi hy').elim
  obtain ⟨c,hc,keep⟩ := all
  exact addBag hc n (fun y hy => keep y (bit_lt hy) hy)

private theorem image_bound {F : M → M → Prop} {s : M} (df : Definable₂ F)
    (total : ∀ a, bit s a → ∃ b, F a b)
    (one : ∀ a b c, bit s a → F a b → F a c → b = c) :
    ∃ b, ∀ z, (∃ x, bit s x ∧ F x z) → lt z b := by
  let P := fun x b => bit s x → ∀ y, F x y → lt y b
  have dp : Definable₂ P := by
    unfold P bit pair S
    definable
  have each (x) : Cutoff.Large (P x) := by
    by_cases hx : bit s x
    · obtain ⟨y,hy⟩ := total x hx
      refine ⟨y,fun b hb _ z hz => ?_⟩
      rw [one x z y hx hz hy]
      exact hb
    · exact ⟨num 0,fun _ _ e => (hx e).elim⟩
  obtain ⟨b,hb⟩ := Cutoff.collect s P dp each
  refine ⟨S b,?_⟩
  rintro z ⟨x,hx,hz⟩
  exact hb _ (lt_succ_self _) x (bit_lt hx) hx z hz

private theorem finite_pred_label {x k : M} (p : predOf x (num 0) k) :
    ∃ i, x = ord (num 0) i := by
  obtain ⟨a,i,rfl,ha⟩ := p
  rcases ha with h|⟨rfl,_⟩
  · exact (not_lt_zero _ h).elim
  · exact ⟨i,rfl⟩

/-- The image row also carries a unique preimage for every member. -/
theorem image_normal_rows {F : M → M → Prop} {s : M} (df : Definable₂ F)
    (n : normal s) (total : ∀ a, bit s a → ∃ b, F a b)
    (one : ∀ a b c, bit s a → F a b → F a c → b = c)
    (inj : ∀ a b c, bit s a → bit s b → F a c → F b c → a = b)
    (fixed : ∀ a b k, bit s a → F a b → (a = ord (num 0) k ↔ b = ord (num 0) k)) :
    ∃ t, normal t ∧ (∀ z, bit t z ↔ ∃ x, bit s x ∧ F x z) ∧
      ∀ z, bit t z → ∃ x, bit s x ∧ F x z ∧ ∀ y, bit s y → F y z → y = x := by
  have dp : Definable (fun z => ∃ x, bit s x ∧ F x z) := by
    unfold bit pair S
    definable
  obtain ⟨b,small⟩ := image_bound df total one
  obtain ⟨t,row,tight⟩ := code_of dp b small
  refine ⟨t,⟨?_,tight⟩,row,?_⟩
  · rintro ⟨i,k,e⟩
    obtain rfl := bounded_pred (s := t) (i := i) (k := k)
      (fun z hz => bit_lt ((e z).mpr hz))
    apply n.1
    refine ⟨num 0,k,fun z => ⟨?_,?_⟩⟩
    · intro hz
      obtain ⟨y,fy⟩ := total z hz
      have py := (e y).mp ((row y).mpr ⟨z,hz,fy⟩)
      obtain ⟨l,yl⟩ := finite_pred_label py
      rw [(fixed z y l hz fy).mpr yl,← yl]
      exact py
    · intro pz
      obtain ⟨l,zl⟩ := finite_pred_label pz
      obtain ⟨x,hx,fx⟩ := (row z).mp ((e z).mpr pz)
      rw [zl,← (fixed x z l hx fx).mpr zl]
      exact hx
  · intro z hz
    obtain ⟨x,hx,fx⟩ := (row z).mp hz
    exact ⟨x,hx,fx,fun y hy fy => inj y x z hy hx fy fx⟩

theorem image_normal {F : M → M → Prop} {s : M} (df : Definable₂ F)
    (n : normal s) (total : ∀ a, bit s a → ∃ b, F a b)
    (one : ∀ a b c, bit s a → F a b → F a c → b = c)
    (inj : ∀ a b c, bit s a → bit s b → F a c → F b c → a = b)
    (fixed : ∀ a b k, bit s a → F a b → (a = ord (num 0) k ↔ b = ord (num 0) k)) :
    ∃ t, normal t ∧ ∀ z, bit t z ↔ ∃ x, bit s x ∧ F x z := by
  obtain ⟨t,nt,row,_⟩ := image_normal_rows df n total one inj fixed
  exact ⟨t,nt,row⟩

end LTF.H6.Names
