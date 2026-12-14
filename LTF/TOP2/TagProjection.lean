import LTF.TOP2.TagReading

/-!
# Transferring the six table tests through the actual reading

All raw points satisfy W. The map to the interpreted world identifies
precisely similar points, and membership can be read at any chosen
parent. These facts transfer both the row constructions and the
translated separation tests. No cuts for a separate raw quotient
are required.
-/
namespace LTF.TOP2.TagProjection
open Laver.Arith LTF.A.Model
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (span)
open LTF.TOP2.TagLevel (Point relation)
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.TOP3 (Reading)

variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}

structure Projects (r : α → α → Prop) (s : β → β → Prop) (q : α → β) : Prop where
  onto : ∀ Y, ∃ y, q y = Y
  same : ∀ x y, G.Sim r x y ↔ q x = q y
  mem : ∀ X y, s X (q y) ↔ ∃ u, r u y ∧ q u = X

/-- The map is obtained from the specified reading, so its codomain
is the very world in which the table matrices are evaluated. -/
theorem ofComponent {M : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
    {i : α → M} (C : Interface.Padding.Component r (L1.Rows.edge a ρ) i)
    (good : ∀ x, G.W r x) (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge)
    (R : Reading a ρ s) : ∃ q, Projects r s q := by
  have names (x : α) : ∃ X, R.link (i x) X :=
    (R.typed (i x)).mp ((TagReading.typedOn C good upper (i x)).mpr ⟨x,rfl⟩)
  let q : α → β := fun x => Classical.choose (names x)
  have link (x : α) : R.link (i x) (q x) := Classical.choose_spec (names x)
  have unique (x : α) (X : β) (h : R.link (i x) X) : q x = X :=
    (R.same (link x) h).mp ((R.same (link x) (link x)).mpr rfl)
  refine ⟨q,⟨?_,?_,?_⟩⟩
  · intro Y
    obtain ⟨d,h⟩ := R.onto Y
    obtain ⟨x,rfl⟩ := (TagReading.typedOn C good upper d).mp
      ((R.typed d).mpr ⟨Y,h⟩)
    exact ⟨x,unique x Y h⟩
  · intro x y
    exact (TagReading.similarOn C same x y).symm.trans (R.same (link x) (link y))
  · intro X y
    obtain ⟨d,hd⟩ := R.onto X
    refine (R.mem hd (link y)).symm.trans ?_
    constructor
    · rintro ⟨w,e,h⟩
      obtain ⟨x,rfl⟩ := C.down y w e
      exact ⟨x,(C.edge x y).mpr e,unique x X h⟩
    · rintro ⟨x,e,h⟩
      exact ⟨(i x),(C.edge x y).mp e,h ▸ link x⟩

theorem ofReading {M : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
    {f P : Form 10} (shape : a.edge = TagReading.padded f P)
    (upper : a.upper = Endpoint.Raw.well a.edge) (same : a.sim = Endpoint.Raw.sim a.edge)
    (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
    (R : Reading a ρ s) : ∃ q, Projects (relation f P ρ) s q :=
  ofComponent (TagReading.component shape ρ) (TagLevel.well f P ρ tr p hp) upper same R

namespace Projects
variable {q : α → β} (H : Projects r s q)
include H

theorem edge {x y : α} (e : r x y) : s (q x) (q y) :=
  (H.mem (q x) y).mpr ⟨x,e,rfl⟩

theorem empty {z : α} (h : G.EmptyAt r z) : G.EmptyAt s (q z) := by
  intro X e
  obtain ⟨x,xz,_⟩ := (H.mem X z).mp e
  exact h x xz

theorem double {x y p : α} (h : G.Double r x y p) :
    G.Double s (q x) (q y) (q p) := by
  intro U
  constructor
  · intro e
    obtain ⟨u,up,rfl⟩ := (H.mem U p).mp e
    rcases (h u).mp up with eq|eq
    · exact .inl (congrArg q eq)
    · exact .inr (congrArg q eq)
  · rintro (rfl|rfl)
    · exact H.edge ((h x).mpr (.inl rfl))
    · exact H.edge ((h y).mpr (.inr rfl))

theorem pair {x y p : α} (h : G.OP r x y p) :
    G.OP s (q x) (q y) (q p) := by
  obtain ⟨u,v,a,b,c⟩ := h
  exact ⟨q u,q v,H.double a,H.double b,H.double c⟩

theorem rows (h : G.Rows r) : G.Rows s := by
  constructor
  · intro X Y
    obtain ⟨x,rfl⟩ := H.onto X
    obtain ⟨y,rfl⟩ := H.onto Y
    obtain ⟨p,hp⟩ := h.two x y
    exact ⟨q p,H.double hp⟩
  · intro A B
    obtain ⟨a,rfl⟩ := H.onto A
    obtain ⟨b,rfl⟩ := H.onto B
    obtain ⟨d,hd⟩ := h.join a b
    refine ⟨q d,fun X => ?_⟩
    constructor
    · intro e
      obtain ⟨x,xd,rfl⟩ := (H.mem X d).mp e
      exact ((hd x).mp xd).elim (fun xa => .inl (H.edge xa)) (fun xb => .inr (H.edge xb))
    · rintro (e|e)
      · obtain ⟨x,xa,rfl⟩ := (H.mem X a).mp e
        exact H.edge ((hd x).mpr (.inl xa))
      · obtain ⟨x,xb,rfl⟩ := (H.mem X b).mp e
        exact H.edge ((hd x).mpr (.inr xb))
  · intro X
    obtain ⟨x,rfl⟩ := H.onto X
    obtain ⟨t,xt,closed⟩ := h.cover x
    refine ⟨q t,H.edge xt,?_⟩
    intro Y yt Z zy
    obtain ⟨y,e,rfl⟩ := (H.mem Y t).mp yt
    obtain ⟨z,g,rfl⟩ := (H.mem Z y).mp zy
    exact H.edge (closed y e z g)
  · intro T
    obtain ⟨t,rfl⟩ := H.onto T
    obtain ⟨b,box⟩ := h.box t
    refine ⟨q b,?_⟩
    intro X Y xt yt
    obtain ⟨x,hx,rfl⟩ := (H.mem X t).mp xt
    obtain ⟨y,hy,rfl⟩ := (H.mem Y t).mp yt
    obtain ⟨p,e,op⟩ := box x y hx hy
    exact ⟨q p,H.edge e,H.pair op⟩

theorem member (x y : α) : G.RepresentsMem r x y ↔ s (q x) (q y) := by
  refine Iff.trans ?_ (H.mem (q x) y).symm
  unfold G.RepresentsMem
  apply exists_congr
  intro u
  exact and_congr Iff.rfl (H.same u x)

omit H in
private theorem mapUpdate (g : α → β) (σ : Nat → α) (k : Nat) (x : α) :
    g ∘ setAt σ k x = setAt (g ∘ σ) k (g x) := by
  funext i
  by_cases e : i = k <;> simp [setAt,e]

theorem raw (good : ∀ x, G.W r x) (p : B.Fm) (σ : Nat → α) :
    Quotient.raw r σ p ↔ Holds s (q ∘ σ) p := by
  induction p generalizing σ with
  | eq x y => exact H.same (σ x) (σ y)
  | mem x y => exact H.member (σ x) (σ y)
  | neg p ih => exact not_congr (ih σ)
  | imp p t ih jt => exact imp_congr (ih σ) (jt σ)
  | all k p ih =>
    have read (x : α) : Quotient.raw r (setAt σ k x) p ↔
        Holds s (setAt (q ∘ σ) k (q x)) p := by
      rw [← mapUpdate q σ k x]
      exact ih _
    constructor
    · intro h Y
      obtain ⟨y,rfl⟩ := H.onto Y
      exact (read y).mp (h y (good y))
    · exact fun h y _ => (read y).mpr (h (q y))

theorem matrix (good : ∀ x, G.W r x) (p : B.Fm) (σ : Nat → α) :
    Holds r σ (Quotient.matrix p).body ↔ Holds s (q ∘ σ) p := by
  rw [Quotient.matrix,B.ArithGraph.holds_conj,Quotient.Code.holds_good,
    Quotient.Code.holds_formula]
  refine Iff.trans (and_iff_right (good (σ 0))) ?_
  let u := fun i => (Quotient.Compile.slot (span p) i).val
  refine (H.raw good p (fun i => σ (u i))).trans (B.Fm.holds_congr p ?_)
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [B.ZFHelpers.above ge] at hi
    contradiction
  exact congrArg (q ∘ σ) (Quotient.Compile.atSlot (Nat.le_of_lt small))

theorem separation (good : ∀ x, G.W r x) (p t : B.Fm) (shape : t = (Quotient.matrix p).body)
    (valid : B.Valid r (B.ZAx.sep t).form) : B.Valid s (B.ZAx.sep p).form := by
  apply Quotient.rawValidOfSlices p
  intro θ B
  let σ : Nat → α := fun i => Classical.choose (H.onto (θ i))
  have rep : q ∘ σ = θ := funext fun i => Classical.choose_spec (H.onto (θ i))
  obtain ⟨b,rfl⟩ := H.onto B
  obtain ⟨d,row⟩ := separate (p := t) valid σ b
  have test (x : α) : Holds r (setAt σ 0 x) t ↔ Holds s (setAt θ 0 (q x)) p := by
    have h := H.matrix good p (setAt σ 0 x)
    rw [mapUpdate,rep] at h
    rw [shape]
    exact h
  refine ⟨q d,fun X => ?_⟩
  constructor
  · intro e
    obtain ⟨x,xd,rfl⟩ := (H.mem X d).mp e
    obtain ⟨xb,hit⟩ := (row x).mp xd
    exact ⟨H.edge xb,(test x).mp hit⟩
  · rintro ⟨e,v⟩
    obtain ⟨x,xb,rfl⟩ := (H.mem X b).mp e
    exact H.edge ((row x).mpr ⟨xb,(test x).mpr v⟩)

theorem support (good : ∀ x, G.W r x) (rows : G.Rows r) {z : α} (no : G.EmptyAt r z)
    (tests : ∀ t ∈ sixMatrices.map (fun p => (Quotient.matrix p).body),
      B.Valid r (B.ZAx.sep t).form) : TableSeparation s := by
  have six : SixSeparation s := by
    intro p hp
    obtain ⟨t,shape⟩ := (show ∃ t : B.Fm, t = (Quotient.matrix p).body from ⟨_,rfl⟩)
    have listed : t ∈ sixMatrices.map (fun p => (Quotient.matrix p).body) :=
      List.mem_map.mpr ⟨p,hp,shape.symm⟩
    exact H.separation good p t shape (tests t listed)
  exact six.withRows (H.rows rows) (H.empty no)

end Projects

#print axioms ofComponent
#print axioms ofReading
#print axioms Projects.rows
#print axioms Projects.member
#print axioms Projects.raw
#print axioms Projects.matrix
#print axioms Projects.separation
#print axioms Projects.support
end LTF.TOP2.TagProjection
