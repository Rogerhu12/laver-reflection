import LTF.TOP2.TagTest
import LTF.TOP2.LabelInternal
import LTF.A.HoldsCollection

/-!
# Finite comparisons for the old row requests

For bounded sets of requests in a PA model, first collect a bound B
covering witnesses to those requests that have a row. Then, for all
candidates below B at once, collect a bound X detecting any failure
of row equality. Both bounds may be nonstandard. The construction
gives neither a computable bound nor a guarantee that a row exists.

Three internal bit tables record eligible names, the original edge
and the requested row with its old-domain guard. A candidate that
passes the comparison below X is itself correct on all inputs.
-/
namespace LTF.TOP2.TagBoxes
open Laver.Arith LTF.A.Model
open LTF.TOP2.LabelMatrices (inputs sat_operationAt)
open LTF.L1.Rows (un rel atUn atRel)

variable {M : Type} [Ops M]

def Exact (P : M → Prop) (r T : M → M → Prop) (q a b : M) :=
  P b ∧ ∀ x, r x b ↔ r x a ∧ P x ∧ T q x

def Pass (B X u v w q a b : M) :=
  lt b B ∧ bit u b ∧ ∀ x, lt x X →
    (bit v (pair (num 0) (pair b x)) ↔ bit w (pair q (pair a x)))

structure Tables (P : M → Prop) (r T : M → M → Prop) (Q A B X u v w : M) : Prop where
  names : lt u (pow (num 2) B) ∧ ∀ b, lt b B → (bit u b ↔ P b)
  edges : lt v (pow (num 2) (pair (S (num 0)) (pair B X))) ∧
    ∀ b x, bit v (pair (num 0) (pair b x)) ↔ lt b B ∧ lt x X ∧ r x b
  targets : lt w (pow (num 2) (pair Q (pair A X))) ∧
    ∀ q a x, bit w (pair q (pair a x)) ↔
      lt q Q ∧ lt a A ∧ lt x X ∧ r x a ∧ P x ∧ T q x
  passes : ∀ q a, lt q Q → lt a A → ∀ b,
    Pass B X u v w q a b ↔ lt b B ∧ Exact P r T q a b
  exists_iff : ∀ q a, lt q Q → lt a A →
    ((∃ b, Exact P r T q a b) ↔ ∃ b, Pass B X u v w q a b)

section Collection
variable [IsPA M] {P : M → Prop} {r T : M → M → Prop}

private theorem candidates (dP : Definable P) (dr : Definable₂ r) (dT : Definable₂ T)
    (Q A : M) : Cutoff.Large (fun B => ∀ q, lt q Q → ∀ a, lt a A →
      (∃ b, Exact P r T q a b) → ∃ b, lt b B ∧ Exact P r T q a b) := by
  let H := fun q a B => (∃ b, Exact P r T q a b) → ∃ b, lt b B ∧ Exact P r T q a b
  have inner (q : M) : Cutoff.Large (fun B => ∀ a, lt a A → H q a B) := by
    refine Cutoff.collect A (H q) ?_ ?_
    · unfold H Exact
      definable
    · intro a
      by_cases ok : ∃ b, Exact P r T q a b
      · obtain ⟨b,hb⟩ := ok
        exact ⟨b,fun _ l _ => ⟨b,l,hb⟩⟩
      · exact ⟨num 0,fun _ _ h => (ok h).elim⟩
  refine Cutoff.collect Q (fun q B => ∀ a, lt a A → H q a B) ?_ inner
  unfold H Exact
  definable

private theorem observations (dP : Definable P) (dr : Definable₂ r) (dT : Definable₂ T)
    (Q A B : M) : Cutoff.Large (fun X => ∀ q, lt q Q → ∀ a, lt a A → ∀ b, lt b B →
      (∀ x, lt x X → (r x b ↔ r x a ∧ P x ∧ T q x)) →
        ∀ x, r x b ↔ r x a ∧ P x ∧ T q x) := by
  let H := fun q a b X =>
    (∀ x, lt x X → (r x b ↔ r x a ∧ P x ∧ T q x)) →
      ∀ x, r x b ↔ r x a ∧ P x ∧ T q x
  have inner (q a : M) : Cutoff.Large (fun X => ∀ b, lt b B → H q a b X) := by
    refine Cutoff.collect B (H q a) ?_ ?_
    · unfold H
      definable
    · intro b
      by_cases ok : ∀ x, r x b ↔ r x a ∧ P x ∧ T q x
      · exact ⟨num 0,fun _ _ _ => ok⟩
      · obtain ⟨x,hx⟩ := Classical.not_forall.mp ok
        exact ⟨x,fun _ l h => (hx (h x l)).elim⟩
  have middle (q : M) : Cutoff.Large (fun X => ∀ a, lt a A → ∀ b, lt b B → H q a b X) := by
    refine Cutoff.collect A (fun a X => ∀ b, lt b B → H q a b X) ?_ (inner q)
    unfold H
    definable
  refine Cutoff.collect Q (fun q X => ∀ a, lt a A → ∀ b, lt b B → H q a b X) ?_ middle
  unfold H
  definable

end Collection

variable (U : Form 9) (E : Form 10) (ρ : Fin 8 → M)

private theorem edge_def :
    Definable₂ (fun x b => sat (ext x (ext b ρ)) E) := by
  apply Cutoff.dp_sat E (fun e : Fin 2 → M => ext (e 0) (ext (e 1) ρ))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var (n := 2) 0
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var (n := 2) 1
  · exact dt_const (n := 2) (ρ k)

/-- The original parent occupies the unused middle input of the program. -/
def target : Form 11 :=
  .and (rel 3 E 0 1) (.and (un 3 U 0) (TagTest.program U E))

private theorem targetAt (q a x : M) :
    sat (ext x (ext a (ext q ρ))) (target U E) ↔
      sat (ext x (ext a ρ)) E ∧ sat (ext x ρ) U ∧ TagTest.test U E ρ q x := by
  rw [target,sat_and,sat_and,atRel 3,atUn 3]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  change sat (inputs ρ q a x) (TagTest.program U E) ↔
    sat (inputs ρ q (num 0) x) (TagTest.program U E)
  rw [TagTest.program,sat_operationAt,sat_operationAt]

variable [IsPA M]

/-- First B and then X may be enlarged arbitrarily past their respective
thresholds. The threshold for X can depend on the chosen B. -/
theorem compare (Q A : M) :
    Cutoff.Large (fun B => Cutoff.Large (fun X => ∃ u v w,
      Tables (fun b => sat (ext b ρ) U) (fun x b => sat (ext x (ext b ρ)) E)
        (TagTest.test U E ρ) Q A B X u v w)) := by
  let P := fun b => sat (ext b ρ) U
  let r := fun x b => sat (ext x (ext b ρ)) E
  let T := TagTest.test U E ρ
  have dP : Definable P := I.Translate.PAInd.definableAt ρ U
  have dr : Definable₂ r := edge_def E ρ
  have dT : Definable₂ T := TagTest.defined U E ρ
  apply (candidates dP dr dT Q A).map
  intro B covers
  apply (observations dP dr dT Q A B).map
  intro X distinguish
  obtain ⟨u,hu,du⟩ := comprehension dP B
  obtain ⟨v,hv,dv⟩ := LabelOperation.internalAt ρ (S (num 0)) B X (rel 3 E 0 1)
  obtain ⟨w,hw,dw⟩ := LabelOperation.internalAt ρ Q A X (target U E)
  have ev (b x : M) : bit v (pair (num 0) (pair b x)) ↔ lt b B ∧ lt x X ∧ r x b := by
    rw [dv,atRel 3]
    exact ⟨And.right,fun h => ⟨lt_succ_self _,h⟩⟩
  have ew (q a x : M) : bit w (pair q (pair a x)) ↔
      lt q Q ∧ lt a A ∧ lt x X ∧ r x a ∧ P x ∧ T q x := by
    rw [dw,targetAt]
  have agrees (q a : M) (hq : lt q Q) (ha : lt a A) (b : M) :
      Pass B X u v w q a b ↔ lt b B ∧ Exact P r T q a b := by
    have point (hb : lt b B) (x : M) (hx : lt x X) :
        (bit v (pair (num 0) (pair b x)) ↔ bit w (pair q (pair a x))) ↔
          (r x b ↔ r x a ∧ P x ∧ T q x) := by
      rw [ev,ew]
      exact iff_congr ⟨fun h => h.2.2,fun h => ⟨hb,hx,h⟩⟩
        ⟨fun h => h.2.2.2,fun h => ⟨hq,ha,hx,h⟩⟩
    constructor
    · rintro ⟨hb,hu',eq⟩
      refine ⟨hb,(du b hb).mp hu',distinguish q hq a ha b hb ?_⟩
      exact fun x hx => (point hb x hx).mp (eq x hx)
    · rintro ⟨hb,pb,eq⟩
      exact ⟨hb,(du b hb).mpr pb,fun x hx => (point hb x hx).mpr (eq x)⟩
  refine ⟨u,v,w,⟨hu,du⟩,⟨hv,ev⟩,⟨hw,ew⟩,agrees,?_⟩
  intro q a hq ha
  constructor
  · intro h
    obtain ⟨b,hb⟩ := covers q hq a ha h
    exact ⟨b,(agrees q a hq ha b).mpr hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,((agrees q a hq ha b).mp hb).2⟩

/-- In the cofinal formulation the candidate bound is fixed before
the observation bound. The candidate itself is allowed to vary. -/
theorem rows
    (h : ∀ q a, sat (ext a ρ) U → ∃ B, ∀ L, ∃ X, lt L X ∧
      ∃ b, lt b B ∧ sat (ext b ρ) U ∧ ∀ x, lt x X →
        (sat (ext x (ext b ρ)) E ↔ sat (ext x (ext a ρ)) E ∧
          sat (ext x ρ) U ∧ TagTest.test U E ρ q x)) :
    TagTest.Rows (fun a => sat (ext a ρ) U) (fun x a => sat (ext x (ext a ρ)) E)
      (fun q x => sat (ext x ρ) U ∧ TagTest.test U E ρ q x) := by
  intro q a ha
  obtain ⟨B,hB⟩ := h q a ha
  obtain ⟨L,hL⟩ := observations (I.Translate.PAInd.definableAt ρ U)
    (edge_def E ρ) (TagTest.defined U E ρ) (S q) (S a) B
  obtain ⟨X,hX,b,hb,hb',eq⟩ := hB L
  exact ⟨b,hb',hL X hX q (lt_succ_self _) a (lt_succ_self _) b hb eq⟩

#print axioms compare
#print axioms rows
end LTF.TOP2.TagBoxes
