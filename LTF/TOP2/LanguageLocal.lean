import LTF.TOP2.LanguageProjection

/-!
# Bounded interpretation on the original rank

Every bound variable ranges over a member of W. Free coordinates
can be arbitrary ambient objects. In particular the atom x ∈ S
uses membership in the given S even if S is outside W. When all
free coordinates already belong to W this interpretation is the
ordinary first-order semantics on the subtype of members of W.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (SubsetOf)
open LTF.G.Numerals (Kit)
variable {α : Type} {r : α → α → Prop} {W : α} {m i : Nat}

def Inside (r : α → α → Prop) (W : α) (x y : Point r W) := r x.val y.val

def Local (r : α → α → Prop) (W : α) (θ : Nat → α) : B.Fm → Prop
  | .eq i j => θ i = θ j
  | .mem i j => r (θ i) (θ j)
  | .neg p => ¬ Local r W θ p
  | .imp p q => Local r W θ p → Local r W θ q
  | .all i p => ∀ x : Point r W, Local r W (setAt θ i x.val) p

theorem internal (p : B.Fm) (θ : Nat → Point r W) :
    Local r W (fun i => (θ i).val) p ↔ Holds (Inside r W) θ p := by
  induction p generalizing θ with
  | eq i j => exact ⟨Subtype.ext,fun e => congrArg Subtype.val e⟩
  | mem i j => exact Iff.rfl
  | neg p ih => exact not_congr (ih θ)
  | imp p q ih jh => exact imp_congr (ih θ) (jh θ)
  | all i p ih =>
    rw [Local,B.Fm.Holds]
    apply forall_congr'
    intro x
    have e : setAt (fun j => (θ j).val) i x.val =
        fun j => (setAt θ i x j).val := by
      funext j
      by_cases h : j = i <;> simp [setAt,h]
    rw [e]
    exact ih _

/-- Bounded first-order separation with unrestricted ambient parameters. -/
def LocalRows (r : α → α → Prop) (W : α) :=
  ∀ (p : B.Fm) (θ : Nat → α), Rep r W (fun x => Local r W (setAt θ 0 x) p)

theorem LocalRows.row (rows : LocalRows r W) (p : B.ArithGraph.Scoped m) (θ : Nat → Point r W) :
    ∃ F, SubsetOf r F W ∧ ∀ x : Point r W,
      r x.val F ↔ Holds (Inside r W) (setAt θ 0 x) p.body := by
  obtain ⟨F,h⟩ := rows p.body (fun j => (θ j).val)
  refine ⟨F,fun x hx => ((h x).mp hx).1,fun x => (h x.val).trans ?_⟩
  have e : setAt (fun j => (θ j).val) 0 x.val = fun j => (setAt θ 0 x j).val := by
    funext j
    by_cases a : j = 0 <;> simp [setAt,a]
  change (r x.val W ∧ Local r W (setAt (fun j => (θ j).val) 0 x.val) p.body) ↔ _
  rw [e]
  exact ⟨fun g => (internal p.body (setAt θ 0 x)).mp g.2,
    fun g => ⟨x.property,(internal p.body (setAt θ 0 x)).mpr g⟩⟩

/-- The finite graph operations used in the formula induction. -/
structure Basis (K : Kit r) (W : α) : Prop where
  maps : ∀ {m : Nat}, 0 < m → Rep r W (fun s => H6.FiniteGraph.Maps r s (K.num m) W)
  same : ∀ {m i j : Nat}, i < m → j < m → Can K W m (fun v => (v i).val = (v j).val)
  member : ∀ {m i j : Nat}, i < m → j < m → Can K W m (fun v => r (v i).val (v j).val)

private inductive Slot (r : α → α → Prop) (W : α) (m : Nat) :
    (Env r W → α) → Prop where
  | fixed (a : α) : Slot r W m (fun _ => a)
  | atIndex (i : Nat) (hi : i < m) : Slot r W m (fun v => (v i).val)

private theorem Slot.weaken {f : Env r W → α} (h : Slot r W m f) :
    Slot r W (m+1) f := by
  cases h with
  | fixed a => exact .fixed a
  | atIndex i hi => exact .atIndex i (Nat.lt_succ_of_lt hi)

private theorem Slot.old {f : Env r W → α} (h : Slot r W m f)
    (u : Env r W) (x : Point r W) : f (bind u m x) = f u := by
  cases h with
  | fixed => rfl
  | atIndex i hi => simp only [bind,if_neg (Nat.ne_of_lt hi)]

namespace Data
variable (d : Data r W)
include d

theorem trim {P : α → Prop} (a : Rep r W P) {F : α} (sub : SubsetOf r F W) :
    G.Row r (fun x => r x F ∧ P x) := by
  obtain ⟨A,h⟩ := d.both (d.mem F) a
  exact ⟨A,fun x => (h x).trans ⟨And.right,fun t => ⟨sub x t.1,t⟩⟩⟩

private theorem constant (K : Kit r) (m : Nat) (P : Prop) : Can K W m (fun _ => P) := by
  by_cases p : P
  · exact ⟨W,fun u => ⟨fun _ => p,fun _ => d.codeIn K u m⟩⟩
  · obtain ⟨D,h⟩ := d.diff W W
    exact ⟨D,fun u => (h _).trans
      ⟨fun t => (t.2 t.1).elim,fun t => (p t).elim⟩⟩

private theorem isPoint (K : Kit r) (hi : i < m) (a : α) :
    Can K W m (fun v => (v i).val = a) := by
  obtain ⟨D,h⟩ := d.rows.two a a
  exact (d.parameter K hi D).congr (fun v => (h _).trans ⟨fun h => h.elim id id,Or.inl⟩)

section
variable (K : Kit r) (aTest : Basis K W)
include aTest

private theorem eqTest {f g : Env r W → α}
    (a : Slot r W m f) (b : Slot r W m g) : Can K W m (fun v => f v = g v) := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y => exact d.constant K m (x = y)
    | atIndex j hj => exact (d.isPoint K hj x).congr (fun _ => eq_comm)
  | atIndex i hi =>
    cases b with
    | fixed y => exact d.isPoint K hi y
    | atIndex j hj => exact aTest.same hi hj

/-- If an ambient parameter is on the left, any successful test
forces it into W by transitivity, so a fresh coordinate suffices. -/
private theorem predecessor (a : α) (hi : i < m) :
    Can K W m (fun v => r a (v i).val) := by
  have last : m < m+1 := Nat.lt_succ_self m
  have h := d.conj (d.isPoint K last a) (aTest.member last (Nat.lt_succ_of_lt hi))
  apply (d.exOfMaps h (aTest.maps (Nat.zero_lt_succ m))).congr
  intro u
  simp only [bind,if_pos rfl,if_neg (Nat.ne_of_lt hi)]
  constructor
  · exact fun ⟨x,e,hx⟩ => e ▸ hx
  · exact fun hit => ⟨⟨a,d.rank.closed _ (u i).property _ hit⟩,rfl,hit⟩

private theorem memTest {f g : Env r W → α}
    (a : Slot r W m f) (b : Slot r W m g) : Can K W m (fun v => r (f v) (g v)) := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y => exact d.constant K m (r x y)
    | atIndex j hj => exact d.predecessor K aTest x hj
  | atIndex i hi =>
    cases b with
    | fixed y => exact d.parameter K hi y
    | atIndex j hj => exact aTest.member hi hj

private theorem interpretWith (p : B.Fm)
    (σ : Env r W → Nat → α) (names : ∀ j, Slot r W m (fun v => σ v j)) :
    Can K W m (fun v => Local r W (σ v) p) := by
  induction p generalizing m σ with
  | eq i j => exact d.eqTest K aTest (names i) (names j)
  | mem i j => exact d.memTest K aTest (names i) (names j)
  | neg p ih => exact d.neg (ih σ names)
  | imp p q ih jh =>
    apply (d.neg (d.conj (ih σ names) (d.neg (jh σ names)))).congr
    intro v
    constructor
    · exact fun no a => Classical.byContradiction fun b => no ⟨a,b⟩
    · exact fun h bad => bad.2 (h bad.1)
  | all i p ih =>
    let τ := fun v : Env r W => setAt (σ v) i (v m).val
    have more (j : Nat) : Slot r W (m+1) (fun v => τ v j) := by
      by_cases e : j = i
      · simp only [τ,setAt,ite_eq_left e]
        exact .atIndex m (Nat.lt_succ_self m)
      · simp only [τ,setAt,ite_eq_right e]
        exact (names j).weaken
    apply (d.allOfMaps (ih (m := m+1) τ more) (aTest.maps (Nat.zero_lt_succ m))).congr
    intro v
    change (∀ x, Local r W (τ (bind v m x)) p) ↔
      ∀ x : Point r W, Local r W (setAt (σ v) i x.val) p
    apply forall_congr'
    intro x
    have same : σ (bind v m x) = σ v := funext fun j => (names j).old v x
    have atLast : bind v m x m = x := by simp only [bind,if_pos rfl]
    exact Iff.of_eq (congrArg (fun θ => Local r W θ p) (show τ (bind v m x) =
      setAt (σ v) i x.val by unfold τ; rw [same,atLast]))

/-- Free parameters retain their original values throughout the binders.
Only the separated variable and the bound variables range over W. -/
theorem rowsOfBasis : LocalRows r W := by
  intro p θ
  let σ := fun v : Env r W => setAt θ 0 (v 0).val
  have names (j : Nat) : Slot r W 1 (fun v => σ v j) := by
    by_cases e : j = 0
    · simp only [σ,setAt,ite_eq_left e]
      exact .atIndex 0 (by decide)
    · simp only [σ,setAt,ite_eq_right e]
      exact .fixed (θ j)
  exact d.finishOfMaps (T := fun x => Local r W (setAt θ 0 x) p)
    (d.interpretWith K aTest p σ names) (aTest.maps (by decide : 0 < 1))

end

variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

theorem stepBasis (K : Kit r) : Basis K W :=
  ⟨fun {_} h => d.allMaps K step h,fun {_ _ _} a b => d.same step K a b,
    fun {_ _ _} a b => d.member step K a b⟩

private theorem interpret (K : Kit r) (p : B.Fm)
    (σ : Env r W → Nat → α) (names : ∀ j, Slot r W m (fun v => σ v j)) :
    Can K W m (fun v => Local r W (σ v) p) :=
  d.interpretWith K (d.stepBasis step K) p σ names

theorem localRow (p : B.Fm) (θ : Nat → α) :
    Rep r W (fun x => Local r W (setAt θ 0 x) p) :=
  d.rowsOfBasis d.kit (d.stepBasis step d.kit) p θ

theorem cut (p : B.Fm) (θ : Nat → α) {F : α} (sub : SubsetOf r F W) :
    G.Row r (fun x => r x F ∧ Local r W (setAt θ 0 x) p) :=
  d.trim (d.localRow step p θ) sub

theorem row (p : B.ArithGraph.Scoped m) (θ : Nat → Point r W) :
    ∃ F, SubsetOf r F W ∧ ∀ x : Point r W,
      r x.val F ↔ Holds (Inside r W) (setAt θ 0 x) p.body :=
  LocalRows.row (d.localRow step) p θ

end Data

#print axioms internal
#print axioms LocalRows.row
#print axioms Data.rowsOfBasis
#print axioms Data.localRow
#print axioms Data.cut
#print axioms Data.row
end LTF.TOP2.RangeCut
