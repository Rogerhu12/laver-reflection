import LTF.TOP2.LabelSyntax
import LTF.TOP2.LabelProfiles
import LTF.E.PAOrbit

/-!
# Original row witnesses on internal input intervals

For each output bound Y, pair and join in the original relation
supply an actual row agreeing with any fixed PA test below Y. A
sentinel at Y avoids assuming an empty row. The least such witness
depends on Y. One internal graph lists these witnesses for every
source code below Q, including when both bounds are nonstandard.

The first bit table reads the original relation at arbitrary row
names. The existing relay changes the row address using the graph.
The body table is built independently from the matrix evaluator.
Their comparisons use the same three bounds and the same addresses.
-/
namespace LTF.TOP2.LabelWitness
open Laver.Arith LTF.A.Model
open LTF.E.Coded.PAQuery (least_hit)
open LTF.E.FGConsumer (Names)
open LTF.L1.Rows (edge rel atRel)
open LabelMatrices (inputs matrices)
open Cutoff (Large)

variable {M : Type} [Ops M]

/-- A row name z for the request q, checked on the interval below Y. -/
def Matches (r P : M → M → Prop) (Y q z : M) :=
  ∀ y, lt y Y → (r y z ↔ P q y)

def First (r P : M → M → Prop) (Y q z : M) :=
  Matches r P Y q z ∧ ∀ w, lt w z → ¬ Matches r P Y q w

section Rows
variable {r P : M → M → Prop} (dr : Definable₂ r) (dP : Definable₂ P)

include dr dP in
private theorem matchesDef (Y : M) : Definable₂ (Matches r P Y) :=
  dp_all (R := fun e : Fin 2 → M => fun y => lt y Y → (r y (e 1) ↔ P (e 0) y))
    (dp_imp (dp_lt (dt_var 0) (dt_const Y))
      (dp_iff (app₂ dr (dt_var 0) (dt_var 2)) (app₂ dP (dt_var 1) (dt_var 0))))

include dr dP in
private theorem firstDef (Y : M) : Definable₂ (First r P Y) := by
  have dm := matchesDef dr dP Y
  exact dp_and dm (dp_all (R := fun e : Fin 2 → M => fun w =>
    lt w (e 1) → ¬ Matches r P Y (e 0) w)
    (dp_imp (dp_lt (dt_var 0) (dt_var 2)) (dp_not (app₂ dm (dt_var 1) (dt_var 0)))))

variable [IsPA M]

include dr dP in
private theorem grow (rows : G.Rows r) (q a Y : M) :
    ∃ z, ∀ y, r y z ↔ r y a ∨ lt y Y ∧ P q y := by
  let D := fun i => ∃ z, ∀ y, r y z ↔ r y a ∨ lt y i ∧ P q y
  have d : Definable D := by
    unfold D
    definable
  apply induction_on Y d
  · refine ⟨a,fun y => ⟨Or.inl,?_⟩⟩
    exact fun h => h.resolve_right (fun g => not_lt_zero y g.1)
  intro i ih
  obtain ⟨z,hz⟩ := ih
  by_cases p : P q i
  · obtain ⟨b,hb⟩ := rows.two i i
    obtain ⟨w,hw⟩ := rows.join z b
    refine ⟨w,fun y => ?_⟩
    have hw' : r y w ↔ r y z ∨ r y b := hw y
    rw [hw',hz,hb,or_self,lt_succ]
    constructor
    · rintro ((h|⟨h,g⟩)|e)
      · exact .inl h
      · exact .inr ⟨.inl h,g⟩
      · subst y
        exact .inr ⟨.inr rfl,p⟩
    · rintro (h|⟨h|e,g⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h,g⟩)
      · exact .inr e
  · refine ⟨z,fun y => ?_⟩
    rw [hz,lt_succ]
    refine or_congr Iff.rfl ⟨fun h => ⟨.inl h.1,h.2⟩,?_⟩
    rintro ⟨h|e,g⟩
    · exact ⟨h,g⟩
    · exact (p (e ▸ g)).elim

include dr dP in
/-- Bounded support gives an exact row when the empty row exists. -/
theorem bounded (rows : G.Rows r) {a : M} (empty : G.EmptyAt r a)
    (q Y : M) (small : ∀ y, P q y → lt y Y) : G.Row r (P q) := by
  obtain ⟨z,hz⟩ := grow dr dP rows q a Y
  refine ⟨z,fun y => (hz y).trans ?_⟩
  exact ⟨fun h => (h.resolve_left (empty y)).2,fun h => .inr ⟨small y h,h⟩⟩

include dr dP in
theorem first (rows : G.Rows r) (Y q : M) : ∃ z, First r P Y q z := by
  obtain ⟨a,ha⟩ := rows.two Y Y
  obtain ⟨z,hz⟩ := grow dr dP rows q a Y
  have ok : Matches r P Y q z := by
    intro y hy
    have no : ¬ r y a := fun h => lt_irrefl Y (by rwa [((ha y).mp h).elim id id] at hy)
    exact (hz y).trans ⟨fun h => (h.resolve_left no).2,fun h => .inr ⟨hy,h⟩⟩
  have dm : Definable (Matches r P Y q) :=
    app₂ (matchesDef dr dP Y) (dt_const q) (dt_var 0)
  exact least_hit dm (b := z) ok

theorem unique {Y q z w : M} (a : First r P Y q z) (b : First r P Y q w) : z = w :=
  le_antisymm (le_of_not_lt (fun k => a.2 _ k b.1)) (le_of_not_lt (fun k => b.2 _ k a.1))

include dr dP in
/-- If there is no global row, every fixed candidate bound eventually
fails. The observation threshold can depend on that candidate bound. -/
theorem escape (q : M) (bad : ¬ G.Row r (P q)) (B : M) :
    Large (fun Y => ∀ z, lt z B → ¬ Matches r P Y q z) := by
  apply Cutoff.collect B (fun z Y => ¬ Matches r P Y q z)
  · unfold Matches
    definable
  · intro z
    obtain ⟨y,h⟩ := Classical.not_forall.mp (show ¬ ∀ y, r y z ↔ P q y from
      fun hit => bad ⟨z,hit⟩)
    exact ⟨y,fun _ hy m => h (m y hy)⟩

include dr dP in
/-- The output bound Y is fixed before any common bound B on the
least witnesses. Neither B nor the graph depends on a query below Q. -/
private theorem graph (rows : G.Rows r) (Q Y : M) :
    Large (fun B => ∃ s, lt s (pow (num 2) (pair B B)) ∧
      ∀ q, lt q Q → ∃ z, lt z B ∧ First r P Y q z ∧
        ∀ i, lt i B → (mark s q i ↔ i = z)) := by
  let H := fun q B => ∃ z, lt z B ∧ First r P Y q z
  have d := firstDef dr dP Y
  have dH : Definable₂ H :=
    dp_ex (R := fun e : Fin 2 → M => fun z => lt z (e 1) ∧ First r P Y (e 0) z)
      (dp_and (dp_lt (dt_var 0) (dt_var 2)) (app₂ d (dt_var 1) (dt_var 0)))
  have all (q : M) : Large (H q) := by
    obtain ⟨z,hz⟩ := first dr dP rows Y q
    exact ⟨z,fun _ h => ⟨z,h,hz⟩⟩
  apply ((Large.bound Q).both (Cutoff.collect Q H dH all)).map
  rintro B ⟨big,got⟩
  obtain ⟨s,hs,get⟩ := square d B
  refine ⟨s,hs,fun q hq => ?_⟩
  obtain ⟨z,hz,least⟩ := got q hq
  refine ⟨z,hz,least,fun i hi => (get q i (lt_trans hq big) hi).trans ?_⟩
  exact ⟨fun h => unique h least,fun e => e.symm ▸ least⟩

end Rows

/-- The graph s contains row names only. The table v reads r before
reindexing. The tables t and u use source codes as the first key. -/
structure Box (r P : M → M → Prop) (Q X Y B s v t u : M) : Prop where
  names : lt s (pow (num 2) (pair B B))
  picks : ∀ q, lt q Q → ∃ z, lt z B ∧ First r P Y q z ∧
    ∀ i, lt i B → (mark s q i ↔ i = z)
  original : lt v (pow (num 2) (pair B (pair X Y))) ∧
    ∀ z x y, bit v (pair z (pair x y)) ↔ lt z B ∧ lt x X ∧ lt y Y ∧ r y z
  relayed : lt t (pow (num 2) (pair Q (pair X Y))) ∧
    ∀ q x y, bit t (pair q (pair x y)) ↔
      lt q Q ∧ lt x X ∧ lt y Y ∧
        ∃ z, lt z B ∧ mark s q z ∧ bit v (pair z (pair x y))
  body : lt u (pow (num 2) (pair Q (pair X Y))) ∧
    ∀ q x y, bit u (pair q (pair x y)) ↔ lt q Q ∧ lt x X ∧ lt y Y ∧ P q y

namespace Box
variable {r P : M → M → Prop} {Q X Y B s v t u : M} (H : Box r P Q X Y B s v t u)
include H

theorem read {q x y z : M} (hq : lt q Q) (hx : lt x X) (hy : lt y Y)
    (hz : lt z B) (chart : ∀ i, lt i B → (mark s q i ↔ i = z)) :
    bit t (pair q (pair x y)) ↔ r y z := by
  rw [H.relayed.2]
  constructor
  · rintro ⟨_,_,_,w,hw,mw,b⟩
    have e := (chart w hw).mp mw
    subst w
    exact ((H.original.2 z x y).mp b).2.2.2
  · intro hit
    exact ⟨hq,hx,hy,z,hz,(chart z hz).mpr rfl,
      (H.original.2 z x y).mpr ⟨hz,hx,hy,hit⟩⟩

/-- Agreement at all three-coordinate addresses, including those
outside the box, where both bits are false. -/
theorem agree (q x y : M) : bit t (pair q (pair x y)) ↔ bit u (pair q (pair x y)) := by
  rw [H.body.2]
  constructor
  · intro h
    obtain ⟨hq,hx,hy,_⟩ := (H.relayed.2 q x y).mp h
    obtain ⟨z,hz,pick,chart⟩ := H.picks q hq
    exact ⟨hq,hx,hy,(pick.1 y hy).mp ((H.read hq hx hy hz chart).mp h)⟩
  · rintro ⟨hq,hx,hy,p⟩
    obtain ⟨z,hz,pick,chart⟩ := H.picks q hq
    exact (H.read hq hx hy hz chart).mpr ((pick.1 y hy).mpr p)

end Box

def value (F : Form 11) (ρ : Fin 8 → M) (q y : M) :=
  sat (inputs ρ q (num 0) y) F

theorem valueDef (F : Form 11) (ρ : Fin 8 → M) : Definable₂ (value F ρ) := by
  apply Cutoff.dp_sat F (fun e : Fin 2 → M => inputs ρ (e 0) (num 0) (e 1))
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact dt_var (n := 2) 1
  refine Fin.cases ?_ (fun l => ?_) i
  · exact dt_const (n := 2) (num 0 : M)
  refine Fin.cases ?_ (fun m => ?_) l
  · exact dt_var (n := 2) 0
  · exact dt_const (n := 2) (ρ m)

variable [IsPA M]

/-- The middle argument is a dummy for both tests. We will only
interpret the original ternary relation when this argument is the
schedule's designated zero. -/
private theorem build (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows (edge a ρ))
    (F : Form 11) (flat : ∀ q x y, sat (inputs ρ q x y) F ↔ value F ρ q y)
    (Q X Y : M) :
    Large (fun B => ∃ s v t u, Box (edge a ρ) (value F ρ) Q X Y B s v t u) := by
  apply (graph (r := edge a ρ) (LabelProfiles.binary a.edge ρ) (valueDef F ρ) rows Q Y).map
  rintro B ⟨s,hs,pick⟩
  obtain ⟨v,hv,old⟩ := LabelOperation.internalAt ρ B X Y (rel 3 a.edge 0 2)
  obtain ⟨t,ht,get⟩ := LabelOperation.internalAt (SourcePA.data v s B X) Q X Y SourcePA.relay
  obtain ⟨u,hu,test⟩ := LabelOperation.internalAt ρ Q X Y F
  refine ⟨s,v,t,u,hs,pick,⟨hv,?_⟩,⟨ht,?_⟩,⟨hu,?_⟩⟩
  · intro z x y
    rw [old,atRel 3] <;> rfl
  · intro q x y
    rw [get,SourcePA.sat_relay]
  · intro q x y
    exact (test q x y).trans (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (flat q x y))))

variable {R : Type} {T : F.Trials R} {c : F.Cond} {D : T.Tasks} {hp : T.live c}
  (N : Names D hp M)

/-- The same original edge on all names. Q and Y precede the common
witness bound B, which may be enlarged arbitrarily at this stage. -/
theorem boxes (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows N.mem)
    (real : N.mem = edge a ρ) (Q Y : M) :
    Large (fun B => ∃ s v t u,
      Box N.mem (value (matrices N a) ρ) Q (S N.zero) Y B s v t u) := by
  rw [real] at rows ⊢
  apply build a ρ rows
  intro q x y
  rw [value,matrices,LabelMatrices.sat_operation,LabelMatrices.sat_operation]

#print axioms bounded
#print axioms first
#print axioms escape
#print axioms Box.agree
#print axioms boxes
end LTF.TOP2.LabelWitness
