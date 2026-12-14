import LTF.H6.FreeReadback
import LTF.A.HoldsCollection

/-! Boolean completion on an internally coded support.
All bounds and codes belong to the arbitrary model of PA. -/
namespace LTF.SUPPLY.Boolean
open Laver.Arith LTF.A.Model LTF.A.Model.Cutoff
open LTF.H6.Free
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (Choices negCode)

variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choices M} {b p s c e : M}

def ClosedSupport (r : M) : Prop :=
  ∀ c, bit r c → ∀ a,
    (c = negCode a → bit r a) ∧
    (∀ d, c = atom 3 a d → bit r a ∧ bit r d)

def Values (r t : M) : Prop :=
  ∀ c, bit r c → ∀ a,
    (c = negCode a → (bit t c ↔ ¬ bit t a)) ∧
    (∀ d, c = atom 3 a d → (bit t c ↔ (bit t a → bit t d)))

theorem completeOn (r t n e : M) (mask : Mask D W b p s)
    (closed : ClosedSupport r) (values : Values r t)
    (agree : ∀ c, bit r c → Leaf c → Asserts p s c e (bit t c)) :
    ∃ u, Compatible p s n e u ∧
      ∀ c, lt c n → bit r c → (bit u c ↔ bit t c) := by
  let R := fun k : M => ∃ u, Compatible p s k e u ∧
    ∀ c, lt c k → bit r c → (bit u c ↔ bit t c)
  have dp : Definable R := by
    unfold Definable R Compatible Laws negCode LTF.H6.Diagonal.atom
    repeat' first
      | apply dp_mark | apply dp_bit | apply dt_pair
      | apply dt_var | apply dt_const | apply dp_eq | apply dp_lt
      | apply dp_not | apply dp_and | apply dp_imp | apply dp_iff
      | apply dp_all | apply dp_ex
  change R n
  apply induction_on n dp
  · refine ⟨num 0,⟨?_,?_⟩,?_⟩
    · exact fun c hc => (not_lt_zero c hc).elim
    · exact fun c hc => (not_lt_zero c hc).elim
    · exact fun c hc => (not_lt_zero c hc).elim
  · intro k ih
    obtain ⟨u,comp,old⟩ := ih
    by_cases hit : bit r k
    · have law : Legal p s k e u (bit t k) := by
        refine ⟨?_,?_,?_,?_⟩
        · intro a eq
          have lo := LTF.H6.Choice.negSmall a
          rw [← eq] at lo
          exact ((values k hit a).1 eq).trans
            (not_congr (old a lo ((closed k hit a).1 eq)).symm)
        · intro a d eq
          have la := LTF.H6.Choice.leftSmall 3 a d
          have ld := LTF.H6.Choice.rightSmall 3 a d
          rw [← eq] at la ld
          have hc := (closed k hit a).2 d eq
          exact ((values k hit a).2 d eq).trans
            (imp_congr (old a la hc.1).symm (old d ld hc.2).symm)
        · intro pos
          exact (agree k hit (mask.leaf k e (.inl pos))).1 pos
        · intro neg
          exact (agree k hit (mask.leaf k e (.inr neg))).2 neg
      obtain ⟨v,ok,keep,last⟩ := advance comp law
      refine ⟨v,ok,?_⟩
      intro c hc support
      rcases lt_succ.mp hc with lo | eq
      · exact (keep c lo).symm.trans (old c lo support)
      · subst c
        exact last
    · obtain ⟨P,law⟩ := chooseBit (mask.leaf k e) (separate mask k e) u
      obtain ⟨v,ok,keep,_⟩ := advance comp law
      refine ⟨v,ok,?_⟩
      intro c hc support
      rcases lt_succ.mp hc with lo | eq
      · exact (keep c lo).symm.trans (old c lo support)
      · subst c
        exact (hit support).elim

/-- Signed soundness at a leaf supplies a bound valid for every mask. -/
theorem stableLeaf {P : Prop}
    (yes : Positive D W c e → P) (no : Negative D W c e → ¬ P) :
    ∃ b, ∀ p s, Mask D W b p s → Asserts p s c e P := by
  by_cases hp : P
  · have fail : ¬ Negative D W c e := fun h => no h hp
    obtain ⟨b,missing⟩ := Classical.not_forall.mp fail
    refine ⟨b,fun p s mask => ⟨fun _ => hp,?_⟩⟩
    exact fun h _ => missing ⟨p,s,mask,byNegative h⟩
  · have fail : ¬ Positive D W c e := fun h => hp (yes h)
    obtain ⟨b,missing⟩ := Classical.not_forall.mp fail
    refine ⟨b,fun p s mask => ⟨?_,fun _ => hp⟩⟩
    exact fun h => (missing ⟨p,s,mask,byPositive h⟩).elim

theorem largeLeaf {P : Prop}
    (yes : Positive D W c e → P) (no : Negative D W c e → ¬ P) :
    Large (fun b => ∀ p s, Mask D W b p s → Asserts p s c e P) := by
  obtain ⟨b,h⟩ := stableLeaf yes no
  exact ⟨b,fun B lt p s m => h p s (weakenBound m (le_of_lt lt))⟩

def Agreement (r t e c b : M) : Prop :=
  bit r c → Leaf c → ∀ p s, Mask D W b p s → Asserts p s c e (bit t c)

theorem collectAgreement (r t n e : M)
    (defined : Definable₂ (Agreement (D := D) (W := W) r t e))
    (yes : ∀ c, bit r c → Leaf c → Positive D W c e → bit t c)
    (no : ∀ c, bit r c → Leaf c → Negative D W c e → ¬ bit t c) :
    Large (fun b => ∀ c, lt c n → Agreement (D := D) (W := W) r t e c b) := by
  apply collect n _ defined
  intro c
  by_cases hr : bit r c
  · by_cases hl : Leaf c
    · exact (largeLeaf (yes c hr hl) (no c hr hl)).map
        (fun _ h _ _ => h)
    · exact ⟨num 0,fun _ _ _ h => (hl h).elim⟩
  · exact ⟨num 0,fun _ _ h => (hr h).elim⟩

/-- One bounded collection supplies a common completion for all
Boolean leaves, including a nonstandard number of such leaves. -/
theorem reflectOn (r t c e : M) (root : bit r c)
    (closed : ClosedSupport r) (values : Values r t)
    (defined : Definable₂ (Agreement (D := D) (W := W) r t e))
    (yes : ∀ a, bit r a → Leaf a → Positive D W a e → bit t a)
    (no : ∀ a, bit r a → Leaf a → Negative D W a e → ¬ bit t a) :
    (Positive D W c e → bit t c) ∧ (Negative D W c e → ¬ bit t c) := by
  obtain ⟨bound,good⟩ := collectAgreement r t r e defined yes no
  have common {p s : M} (m : Mask D W (S bound) p s) :
      ∃ u, Compatible p s (S c) e u ∧ (bit u c ↔ bit t c) := by
    have leafAgreement (a : M) (ha : bit r a) (la : Leaf a) :
        Asserts p s a e (bit t a) :=
      good (S bound) (lt_succ_self bound) a (H6.Names.bit_lt ha) ha la p s m
    obtain ⟨u,comp,read⟩ := completeOn r t (S c) e m closed values leafAgreement
    exact ⟨u,comp,read c (lt_succ_self _) root⟩
  constructor
  · intro h
    obtain ⟨p,s,m,force⟩ := h (S bound)
    obtain ⟨u,comp,read⟩ := common m
    exact read.mp ((force u comp).mpr trivial)
  · intro h truth
    obtain ⟨p,s,m,force⟩ := h (S bound)
    obtain ⟨u,comp,read⟩ := common m
    exact (force u comp).mp (read.mpr truth)

/-- Slots c,b,h,e,r,t before the two mask binders. -/
def agreementF (w : Form 4) : Form 6 :=
  .imp (H6.Names.Code.digit (.var 4) (.var 0))
    (.imp (leafF (.var 0))
      (.all (.all (.imp (maskF w (.var 4) (.var 3) (.var 1) (.var 0))
        (assertsF (.var 1) (.var 0) (.var 2) (.var 5)
          (H6.Names.Code.digit (.var 7) (.var 2)))))))

theorem agreementAt (w : Form 4) (h e r t c b : M) :
    sat (ext c (ext b (ext h (ext e (ext r (ext t Fin.elim0)))))) (agreementF w) ↔
      Agreement (D := H6.Tower.names h) (W := H6.Choice.chart w) r t e c b := by
  simp only [agreementF,sat,sat_leaf,sat_mask,sat_asserts,H6.Names.Code.sat_digit,val]
  <;> rfl

theorem agreementDef (w : Form 4) (h e r t : M) :
    Definable₂ (Agreement (D := H6.Tower.names h) (W := H6.Choice.chart w) r t e) := by
  let σ := fun a : Fin 2 → M =>
    ext (a 0) (ext (a 1) (ext h (ext e (ext r (ext t Fin.elim0)))))
  have eq : (fun a : Fin 2 → M =>
      Agreement (D := H6.Tower.names h) (W := H6.Choice.chart w) r t e (a 0) (a 1)) =
      (fun a => sat (σ a) (agreementF w)) :=
    funext fun a => propext (agreementAt w h e r t (a 0) (a 1)).symm
  unfold Definable₂
  rw [eq]
  apply dp_sat
  intro j
  refine Fin.cases (dt_var 0) (fun j => ?_) j
  refine Fin.cases (dt_var 1) (fun j => ?_) j
  exact dt_const ((ext h (ext e (ext r (ext t Fin.elim0)))) j)

theorem reflect (w : Form 4) (h r t c e : M) (root : bit r c)
    (closed : ClosedSupport r) (values : Values r t)
    (yes : ∀ a, bit r a → Leaf a →
      Positive (H6.Tower.names h) (H6.Choice.chart w) a e → bit t a)
    (no : ∀ a, bit r a → Leaf a →
      Negative (H6.Tower.names h) (H6.Choice.chart w) a e → ¬ bit t a) :
    (Positive (H6.Tower.names h) (H6.Choice.chart w) c e → bit t c) ∧
    (Negative (H6.Tower.names h) (H6.Choice.chart w) c e → ¬ bit t c) :=
  reflectOn r t c e root closed values (agreementDef w h e r t) yes no

#print axioms completeOn
#print axioms collectAgreement
#print axioms reflect
end LTF.SUPPLY.Boolean
