import LTF.TOP3.OffsetRead
import LTF.TOP3.Unit
import LTF.TOP3.Padding
import LTF.TOP3.Boundary
import LTF.TOP2.InterfaceQuotient

/-!
# Selecting an ordinal slice in the bottom cut

Three fixed formulas are compared along the cuts. The first is the
well-foundedness test. The other two are the raw ordinal matrix and
its separation instance. The first well-founded row is obtained by
applying the original output law to the same name as in T03.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.Fm (setAt)
open LTF.TOP2.Quotient (matrix holds_matrix)
open LTF.TOP3.Unit (Row Slice)
variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {t : M} (A : Family M)

def goodTest := (TOP2.Quotient.Code.good (m := 1) 0).body
def ordinalTest := (B.EmbeddingFormula.ordinal (m := 1) 0).body

/-- An edge into a top label is an ambient edge. Outside the top
cut the edge may have a different definition. -/
structure Presents {t : M} (L : G.Level (A.rel t))
    (R : Reading a ρ L.mem) : Prop where
  edgeAt : ∀ x, A.cut t x → ∀ w, L1.Rows.edge a ρ w x ↔ A.edge w x
  linked : ∀ x X, R.link x X ↔
    ∃ hx : A.cut t x, ∃ g : G.W (A.rel t) ⟨x,hx⟩, L.cls ⟨x,hx⟩ g = X

def Starts (t : M) :=
  ∃ x, A.cut (S (num 0)) x ∧ ∀ w, A.edge w x ↔
    A.cut (num 0) w ∧ ∃ g : A.cut t w, G.W (A.rel t) ⟨w,g⟩

structure Filters (t : M) : Prop where
  rise : A.Rises t
  down : A.Descends t
  one : le (S (num 0)) t
  starts : A.Starts t
  well : A.Inclusions t goodTest
  ordinal : A.Inclusions t (matrix ordinalTest).body
  ordinalSep : A.Inclusions t (B.ZAx.sep (matrix ordinalTest).body).form

variable {A} {L : G.Level (A.rel t)} {R : Reading a ρ L.mem}
  {i : M}

theorem Presents.typed (D : A.Presents L R) (x : M) :
    sat (ext x ρ) a.upper ↔ ∃ h : A.cut t x, G.W (A.rel t) ⟨x,h⟩ := by
  rw [R.typed]
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨p,g,_⟩ := (D.linked _ _).mp hX
    exact ⟨p,g⟩
  · rintro ⟨p,g⟩
    exact ⟨_,(D.linked _ _).mpr ⟨p,g,rfl⟩⟩

theorem Presents.typedOfEdges (D : A.Presents L R) {x : M}
    (loc : A.cut t x) (all : ∀ w, A.edge w x → sat (ext w ρ) a.upper) :
    sat (ext x ρ) a.upper := by
  refine (D.typed x).mpr ⟨loc,G.W.up ?_⟩
  intro w e
  obtain ⟨_,hw⟩ := (D.typed w.val).mp (all _ e)
  exact hw

theorem Presents.starts (D : A.Presents L R) {W : L.World}
    (boundary : R.Boundary W) (truth : ∃ p, ∀ x, A.test p x)
    (copy : ∀ x, sat (ext x ρ) a.upper → A.cut (num 0) x →
      ∃ d, sat (ext d (ext x ρ)) a.copy) : A.Starts t := by
  obtain ⟨u,hu,raw⟩ := boundary
  obtain ⟨high,_⟩ := (D.linked u W).mp hu
  obtain ⟨p,all⟩ := truth
  obtain ⟨b,old,row⟩ := A.raw u p
  refine ⟨b,old,?_⟩
  intro w
  have read := (D.edgeAt u high w).symm.trans
    (Reading.rawAt (a := a) (ρ := ρ) u w raw)
  refine (row w).trans ?_
  constructor
  · rintro ⟨low,e,_⟩
    exact ⟨low,(D.typed w).mp ((read.mp e).2)⟩
  · rintro ⟨low,g⟩
    have typed := (D.typed w).mpr g
    exact ⟨low,read.mpr ⟨copy w typed low,typed⟩,all w⟩

private theorem decode (L : G.Level (A.rel t)) (x : A.Tag t)
    (hx : G.W (A.rel t) x) (w : A.Tag t) :
    LTF.B.Fm.Holds (A.rel t) (setAt (fun _ => x) 0 w) (matrix ordinalTest).body ↔
      L.Pull (G.Ordinal L.mem) w := by
  let θ := fun _ : Nat => L.cls x hx
  have names : TOP2.Quotient.Names L (fun _ => x) θ := fun _ => ⟨hx,rfl⟩
  refine (holds_matrix L ordinalTest names w).trans ?_
  unfold G.Level.Pull
  apply exists_congr
  intro g
  exact TOP2.holds_ordinal (m := 1) (θ := setAt θ 0 (L.cls w g)) 0

variable [IsPA M]

theorem presentsOn (L : G.Level (A.rel t)) (g : A.Guard t a ρ)
    (d : A.Descends t) : A.Presents L (A.reading t L g) :=
  ⟨fun x hx => A.onCut t g (A.downAt d (le_refl t)) hx,fun _ _ => Iff.rfl⟩

theorem Filters.typedAt (F : A.Filters t) (D : A.Presents L R)
    (h : le i t) (w : A.Tag i) :
    G.W (A.rel i) w ↔ sat (ext w.val ρ) a.upper := by
  let W := A.embed F.rise h (le_refl t) w
  have eq := A.holdsBetween F.rise F.well h (le_refl t)
    (fun _ => w) (fun _ => W) (fun _ => rfl)
  unfold goodTest at eq
  rw [TOP2.Quotient.Code.holds_good,TOP2.Quotient.Code.holds_good] at eq
  exact eq.trans ((show G.W (A.rel t) W ↔
      ∃ g : A.cut t w.val, G.W (A.rel t) ⟨w.val,g⟩ from
    ⟨fun k => ⟨W.property,k⟩,fun ⟨_,k⟩ => k⟩).trans (D.typed w.val).symm)

theorem Filters.start (F : A.Filters t) (D : A.Presents L R) :
    ∃ x, A.cut (S (num 0)) x ∧ Row a ρ (A.cut (num 0)) x := by
  obtain ⟨x,old,raw⟩ := F.starts
  have xt : A.cut t x := (A.embed F.rise F.one (le_refl t) ⟨x,old⟩).property
  have row (w : M) : A.edge w x ↔ A.cut (num 0) w ∧ sat (ext w ρ) a.upper :=
    (raw w).trans (and_congr Iff.rfl (D.typed w).symm)
  exact ⟨x,old,D.typedOfEdges xt (fun w e => ((row w).mp e).2),
    fun w => (D.edgeAt _ xt w).trans (row w)⟩

theorem Filters.slice (F : A.Filters t) (D : A.Presents L R)
    (sep : ∀ p, B.Valid (A.rel t) (B.ZAx.sep p).form) :
    Slice R (A.cut (num 0)) := by
  intro b old typed
  let B₀ : A.Tag (num 0) := ⟨b,old⟩
  let B' := A.embed F.rise (zero_le t) (le_refl t) B₀
  obtain ⟨_,gb⟩ := (D.typed b).mp typed
  have g : G.W (A.rel t) B' := gb
  obtain ⟨q,hq⟩ : ∃ q : B.Fm, q = (matrix ordinalTest).body := ⟨_,rfl⟩
  have comp : A.Inclusions t (B.ZAx.sep q).form := by
    rw [hq]
    exact F.ordinalSep
  have valid : B.Valid (A.rel (num 0)) (B.ZAx.sep q).form :=
    A.validBelow (p := (B.ZAx.sep q).form) F.rise comp (zero_le t) (sep q)
  obtain ⟨d,f⟩ := TOP2.separate (p := q) valid (fun _ => B₀) B₀
  rw [hq] at f
  have dt := (A.embed F.rise (zero_le t) (le_refl t) d).property
  have row (w : M) : A.edge w d.val ↔ A.edge w b ∧
      ∃ h : A.cut t w, L.Pull (G.Ordinal L.mem) ⟨w,h⟩ := by
    by_cases hw : A.cut (num 0) w
    · let x : A.Tag (num 0) := ⟨w,hw⟩
      let y := A.embed F.rise (zero_le t) (le_refl t) x
      have eq := A.holdsBetween F.rise F.ordinal (zero_le t) (le_refl t)
        (setAt (fun _ => B₀) 0 x) (setAt (fun _ => B') 0 y) (by
          intro k
          by_cases e : k = 0 <;> simp only [setAt,e,↓reduceIte] <;> rfl)
      exact (f x).trans (and_congr Iff.rfl (eq.trans ((decode L B' g y).trans
        ⟨fun z => ⟨y.property,z⟩,fun ⟨_,z⟩ => z⟩)))
    · exact ⟨fun e => (hw (A.down _ _ d.property e)).elim,
        fun e => (hw (A.down _ _ old e.1)).elim⟩
  have good : sat (ext d.val ρ) a.upper := by
    apply D.typedOfEdges dt
    intro w e
    obtain ⟨h,k,_⟩ := ((row w).mp e).2
    exact (D.typed w).mpr ⟨h,k⟩
  refine ⟨d.val,d.property,good,?_⟩
  intro w Z wZ
  obtain ⟨h,k,rfl⟩ := (D.linked _ _).mp wZ
  exact ((D.edgeAt _ dt w).trans (row w)).trans (and_congr
    (D.edgeAt b B'.property w).symm ⟨fun ⟨_,_,o⟩ => o,fun o => ⟨h,k,o⟩⟩)

#print axioms Presents.starts
#print axioms Filters.start
#print axioms Filters.slice
end LTF.TOP3.Offset.Family
