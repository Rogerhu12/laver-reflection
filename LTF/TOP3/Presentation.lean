import LTF.TOP3.Connect
import LTF.TOP3.OffsetGraph

/-! T3-R. A candidate interpretation attached to three arithmetic
formulas. The copy is the identity on the trimmed lower cut. This file
does not identify any of the three formulas with the fixed H6 tower. -/
namespace LTF.TOP3.Offset

open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn atRel pop un rel)
open Family (src dst top)
variable {M : Type} [Ops M] {ρ : Fin 8 → M} {a : I.Levels}

structure Display where
  edge : Form 10
  ambient : Form 9
  old : Form 9

namespace Display
variable (D : Display)

private def input : I.Levels := ⟨D.old,D.ambient,D.edge,D.edge,D.edge⟩

def levels : I.Levels :=
  let b := Family.padded D.input D.ambient
  let low := Form.and D.old b.upper
  { b with lower := low, copy := .and (un 2 low 0) (.eq (.var 0) (.var 1)) }

theorem copy (x y : M) :
    sat (ext x (ext y ρ)) D.levels.copy ↔
      (sat (ext x ρ) D.old ∧ sat (ext x ρ) D.levels.upper) ∧ x = y := by
  change sat (ext x (ext y ρ)) (.and (un 2 (.and D.old D.levels.upper) 0)
    (.eq (.var 0) (.var 1))) ↔ _
  rw [sat_and,atUn 2,sat_and] <;> rfl

theorem image (x : M) :
    (∃ y, sat (ext y (ext x ρ)) D.levels.copy) ↔
      sat (ext x ρ) D.old ∧ sat (ext x ρ) D.levels.upper := by
  constructor
  · rintro ⟨y,k⟩
    obtain ⟨pair,rfl⟩ := (D.copy y x).mp k
    exact pair
  · exact fun h => ⟨x,(D.copy x x).mpr ⟨h,rfl⟩⟩

theorem preserves : sat ρ D.levels.preserves := by
  change sat ρ (.all (.all (.imp (rel 2 D.levels.copy 1 0)
    (.iff (un 2 D.levels.lower 1) (un 2 D.levels.upper 0)))))
  simp only [sat,sat_iff,atRel 2,atUn 2,pop 1,pop 0]
  intro x y h
  obtain ⟨both,rfl⟩ := (D.copy x y).mp h
  exact ⟨fun _ => both.2,fun _ => (sat_and ..).mpr both⟩

theorem upward : sat ρ D.levels.upward := by
  change sat ρ (.all (.imp (.all (.imp (rel 2 D.levels.edge 0 1)
    (un 2 D.levels.upper 0))) (un 1 D.levels.upper 0)))
  simp only [sat,atRel 2,atUn 2,atUn 1,pop 0,pop 1]
  intro x below
  have read (y : M) : sat (ext y ρ) D.levels.upper ↔ G.W (Rows.edge D.levels ρ) y :=
    LV.wellAt D.levels.edge ρ y
  exact (read x).mpr (G.W.up (fun y e => (read y).mp (below y e)))

/-- The three formulas are fixed before choosing the model and
environment. Only the top and target instances of the cut are needed. -/
structure Fits (ρ : Fin 8 → M) (A : Family M) : Prop where
  edge : ∀ x y, sat (ext x (ext y ρ)) D.edge ↔ A.edge x y
  ambient : ∀ x, sat (ext x ρ) D.ambient ↔ A.cut (top (ρ 0)) x
  old : ∀ x, sat (ext x ρ) D.old ↔ A.cut (dst (ρ 0)) x

variable {D} {A : Family M}

theorem Fits.guard (f : D.Fits ρ A) : A.Guard (top (ρ 0)) D.levels ρ :=
  ⟨A.padded_edge (top (ρ 0)) (a := D.input) f.ambient f.edge,rfl,rfl⟩

theorem Fits.copyAt (f : D.Fits ρ A) (x : M) (h : sat (ext x ρ) D.levels.upper) :
    A.cut (dst (ρ 0)) x ↔ ∃ d, sat (ext d (ext x ρ)) D.levels.copy := by
  rw [D.image, f.old]
  exact ⟨fun e => ⟨e,h⟩,fun e => e.1⟩

theorem Fits.unit (f : D.Fits ρ A) {d : M}
    (row : ∀ x, Rows.edge D.levels ρ x d ↔
      A.cut (dst (ρ 0)) x ∧ sat (ext x ρ) D.levels.upper) :
    sat ρ D.levels.unitRow := by
  change sat ρ (.ex (.all (.iff (rel 2 D.levels.edge 0 1)
    (.ex (rel 3 D.levels.copy 0 1)))))
  simp only [sat_ex,sat,sat_iff,atRel 2,atRel 3,pop 0,pop 1,pop 2]
  refine ⟨d,fun x => (row x).trans ?_⟩
  exact (and_congr (f.old x).symm Iff.rfl).trans (D.image x).symm

/-- Off the top cut the only incident edge is a self-loop, so its
trimmed row is empty. On the cut use separation by the well-foundedness
test, also for parameters which are themselves ill-founded. -/
theorem Fits.slice [IsPA M] (f : D.Fits ρ A)
    (p : A.Recipe (ρ 0)) {d : M} (hd : A.cut (top (ρ 0)) d) :
    sat ρ D.levels.slice := by
  let t := top (ρ 0)
  have g := f.guard
  change sat ρ (.all (.ex (.all (.iff (rel 3 D.levels.edge 0 1)
    (.and (rel 3 D.levels.edge 0 2) (un 3 D.levels.upper 0))))))
  simp only [sat,sat_ex,sat_iff,sat_and,atRel 3,atUn 3,pop 0,pop 1,pop 2]
  intro x
  have select : ∃ z : A.Tag t, ∀ y : A.Tag t, A.rel t y z ↔
      Rows.edge D.levels ρ y.val x ∧ G.W (A.rel t) y := by
    by_cases h : A.cut t x
    · obtain ⟨z,rule⟩ := TOP2.Quotient.goodSlice (p.highSeparation _) ⟨x,h⟩
      refine ⟨z,fun y => (rule y).trans (and_congr ?_ Iff.rfl)⟩
      rw [g.raw]
      exact (A.initial t).edge y ⟨x,h⟩
    · let b : A.Tag t := ⟨d,hd⟩
      obtain ⟨z,rule⟩ := TOP2.separate (p.highSeparation (.neg (.eq 0 0))) (fun _ => b) b
      refine ⟨z,fun y => ⟨fun e => (((rule y).mp e).2 rfl).elim,?_⟩⟩
      rintro ⟨e,_⟩
      rw [g.raw] at e
      exact (h (A.follow t y.property e).1).elim
  obtain ⟨z,rule⟩ := select
  refine ⟨z.val,?_⟩
  intro y
  change Rows.edge D.levels ρ y z.val ↔ Rows.edge D.levels ρ y x ∧ sat (ext y ρ) D.levels.upper
  constructor
  · intro e
    rw [g.raw] at e
    rcases e with ⟨hy,_,e⟩ | ⟨eq,miss⟩
    · have k := (rule ⟨y,hy⟩).mp e
      exact ⟨k.1,(A.typed t g y).mpr ⟨hy,k.2⟩⟩
    · exact (miss (eq.symm ▸ z.property)).elim
  · rintro ⟨e,ok⟩
    obtain ⟨hy,well⟩ := (A.typed t g y).mp ok
    rw [g.raw]
    exact .inl ⟨hy,z.property,(rule ⟨y,hy⟩).mpr ⟨e,well⟩⟩

end Display

theorem invariant {α : Type} {r : α → α → Prop} (R : Reading a ρ r) :
    sat ρ a.invariant := by
  change sat ρ (.all (.imp (un 1 a.upper 0) (.all (.all
    (.imp (un 3 a.upper 1) (.imp (rel 3 a.sim 2 1) (.imp (un 3 a.upper 0)
      (.iff (Top.member a 3 0 1) (Top.member a 3 0 2)))))))))
  simp only [sat,sat_iff,atUn 1,atUn 3,atRel 3,pop 0,pop 1,pop 2]
  intro t ht u v hu eq hv
  obtain ⟨T,nt⟩ := (R.typed t).mp ht
  obtain ⟨U,nu⟩ := (R.typed u).mp hu
  obtain ⟨V,nv⟩ := (R.typed v).mp hv
  have e : T = U := (R.same nt nu).mp eq
  let σ := ext v (ext u (ext t ρ))
  exact (R.member (j := 3) σ 0 1 rfl nv nu).trans
    (R.member (j := 3) σ 0 2 rfl nv (show R.link t U from e ▸ nt)).symm

#print axioms Display.upward
#print axioms Display.Fits.slice
#print axioms invariant
end LTF.TOP3.Offset
