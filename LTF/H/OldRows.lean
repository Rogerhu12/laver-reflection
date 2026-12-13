import LTF.Endpoint.Rows
import LTF.L1.Rows

/-! The low test in L1 on H5's identity copy. A falling old row
can be cut by the actual image row before moving it upstairs.
In the other direction only falling rows need a predecessor test. -/
namespace LTF.Endpoint.OldRows
open Laver.Arith LTF.A.Model
open LTF.L1

set_option maxRecDepth 4096

/-- Read the lower incidence relation without changing the endpoints
of the original copy graph. -/
def restricted : I.Levels := { a with edge := oldEdge }

/-- For an old falling row, its old part must still supply a
predecessor for every old member. No condition on the other rows. -/
def retain : Form 8 :=
  .all (.imp (Rows.un 1 (Rows.old a) 0)
    (.imp (Rows.un 1 (Rows.falling a) 0) (Rows.un 1 (Rows.falling restricted) 0)))

private theorem cutFalling {X : Type} {O : X → Prop} {U L : X → X → Prop}
    (rel : ∀ x s, L x s ↔ O x ∧ O s ∧ U x s)
    (unit : ∃ z, ∀ x, U x z ↔ O x)
    (cut : ∀ s, O s → ∀ z, ∃ b, O b ∧ ∀ v, U v b ↔ U v s ∧ U v z)
    {x s : X} (xs : L x s) (fall : G.Falling L s) :
    ∃ b, O b ∧ U x b ∧ G.Falling U b := by
  obtain ⟨ox,os,e⟩ := (rel x s).mp xs
  obtain ⟨z,image⟩ := unit
  obtain ⟨b,ob,slice⟩ := cut s os z
  refine ⟨b,ob,(slice x).mpr ⟨e,(image x).mpr ox⟩,?_⟩
  intro v vb
  obtain ⟨vs,vz⟩ := (slice v).mp vb
  obtain ⟨u,us,uv⟩ := fall v ((rel v s).mpr ⟨(image v).mp vz,os,vs⟩)
  obtain ⟨ou,_,edgeUS⟩ := (rel u s).mp us
  exact ⟨u,(slice u).mpr ⟨edgeUS,(image u).mpr ou⟩,((rel u v).mp uv).2.2⟩

variable {M : Type} [Ops M]

private theorem imageAt (ρ : Fin 8 → M) (y : M) :
    sat (ext y ρ) (Rows.old a) ↔ sat (ext y ρ) source.old := by
  simp only [Rows.old,sat_ex,Rows.atRel 2,Rows.pop 0,Rows.pop 1]
  change (∃ x, sat (ext x (ext y ρ)) source.copy) ↔ _
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hx,eq⟩ := (source.copy_spec ρ x y).mp h
    subst x
    exact hx
  · exact fun h => ⟨y,(source.copy_spec ρ y y).mpr ⟨h,rfl⟩⟩

private theorem relation (ρ : Fin 8 → M) (x s : M) :
    Rows.edge restricted ρ x s ↔ sat (ext x ρ) (Rows.old a) ∧
      sat (ext s ρ) (Rows.old a) ∧ Rows.edge a ρ x s := by
  rw [imageAt,imageAt]
  change sat (ext x (ext s ρ)) oldEdge ↔ _
  rw [oldEdge,sat_and,I.sat_skip,sat_and,sat_lift] <;> rfl

private theorem wellAt (f : Form 10) (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) (Raw.well f) ↔ G.W (fun y z => sat (ext y (ext z ρ)) f) x := by
  have e : Raw.two = Rows.rel := rfl
  simp only [Raw.well, e, sat, sat_and, sat_ex, Rows.atRel 2, Rows.atRel 3,
    Rows.atRel 4, Rows.pop 0, Rows.pop 1, Rows.pop 2, Rows.pop 3] <;> rfl

private theorem imageRow (ρ : Fin 8 → M) (h : sat ρ a.unitRow) :
    ∃ z, ∀ x, Rows.edge a ρ x z ↔ sat (ext x ρ) (Rows.old a) := by
  change sat ρ (.ex (.all (.iff (Rows.rel 2 a.edge 0 1) (.ex (Rows.rel 3 a.copy 0 1))))) at h
  simp only [sat_ex, sat, sat_iff, Rows.atRel 2, Rows.atRel 3,
    Rows.pop 0, Rows.pop 1, Rows.pop 2] at h
  obtain ⟨z,eq⟩ := h
  refine ⟨z,fun x => ?_⟩
  simp only [Rows.old,sat_ex,Rows.atRel 2,Rows.pop 0,Rows.pop 1]
  exact eq x

def reflect : Form 8 :=
  .all (.all (.imp (Rows.rel 2 a.copy 1 0)
    (.imp (Rows.un 2 a.upper 0) (Rows.un 2 a.lower 1))))

/-- The upper-to-lower half of preserves needs only G01 and R04.
Intersect the proposed falling row with the image of the copy. -/
theorem reflectUpper (domain : q.Domain r.selected) (window : Proof r.selected available)
    (cut : Proof (r.qualified q) (Rows.cut a)) : Proof (r.qualified q) reflect := by
  apply I.consequence
  intro N ops pa ρ ctx
  have z := imageRow ρ (soundCtx (unitRow domain window) ρ ctx)
  have slice := soundCtx cut ρ ctx
  simp only [reflect, Rows.cut, sat, sat_iff, sat_ex, sat_and,
    Rows.atUn 1, Rows.atUn 2, Rows.atUn 3, Rows.atRel 2, Rows.atRel 3,
    Rows.atRel 4, Rows.pop 0, Rows.pop 1, Rows.pop 2, Rows.pop 3] at slice ⊢
  intro x y cp
  have eq := ((source.copy_spec ρ x y).mp cp).2
  subst x
  change sat (ext y ρ) (Raw.well edge) → sat (ext y ρ) (Raw.well oldEdge)
  rw [wellAt,wellAt]
  change G.W (Rows.edge a ρ) y → G.W (Rows.edge restricted ρ) y
  rintro high ⟨s,ys,fall⟩
  obtain ⟨b,_,yb,bad⟩ := cutFalling (relation ρ) z slice ys fall
  exact high ⟨b,yb,bad⟩

/-- Downward closure of the image is sufficient for retain. It is
stronger than having a predecessor only inside falling rows. -/
theorem retainOfClosed
    (closed : Proof (r.qualified q) (Rows.closed { a with upper := Rows.old a })) :
    Proof (r.qualified q) retain := by
  apply I.consequence
  intro N ops pa ρ ctx
  have down := soundCtx closed ρ ctx
  change sat ρ (.all (.imp (Rows.un 1 (Rows.old a) 0) (.all
    (.imp (Rows.rel 2 a.edge 0 1) (Rows.un 2 (Rows.old a) 0))))) at down
  simp only [retain, sat, Rows.atUn 1, Rows.atUn 2, Rows.atRel 2,
    Rows.pop 0, Rows.pop 1, Rows.fallingAt] at down ⊢
  intro s os fall v vs
  obtain ⟨ov,_,edgeVS⟩ := (relation ρ v s).mp vs
  obtain ⟨u,us,uv⟩ := fall v edgeVS
  have ou := down s os u us
  exact ⟨u,(relation ρ u s).mpr ⟨ou,os,us⟩,(relation ρ u v).mpr ⟨ou,ov,uv⟩⟩

/-- R02 with only the local falling-row condition in addition to
the already requested image and intersection operations. -/
theorem low (domain : q.Domain r.selected) (window : Proof r.selected available)
    (cut : Proof (r.qualified q) (Rows.cut a))
    (keep : Proof (r.qualified q) retain) : Proof (r.qualified q) (Rows.low a) := by
  apply I.consequence
  intro N ops pa ρ ctx
  have z := imageRow ρ (soundCtx (unitRow domain window) ρ ctx)
  have slice := soundCtx cut ρ ctx
  have down := soundCtx keep ρ ctx
  simp only [Rows.low, Rows.cut, retain, sat, sat_iff, sat_ex, sat_and,
    Rows.atUn 1, Rows.atUn 2, Rows.atUn 3, Rows.atRel 2, Rows.atRel 3,
    Rows.atRel 4, Rows.pop 0, Rows.pop 1, Rows.pop 2, Rows.pop 3, Rows.fallingAt]
    at slice down ⊢
  intro x y cp
  obtain ⟨old,eq⟩ := (source.copy_spec ρ x y).mp cp
  subst x
  have oy := (imageAt ρ y).mpr old
  change sat (ext y ρ) (Raw.well oldEdge) ↔ _
  rw [wellAt]
  change G.W (Rows.edge restricted ρ) y ↔ _
  constructor
  · rintro good ⟨s,os,ys,fall⟩
    exact good ⟨s,(relation ρ y s).mpr ⟨oy,os,ys⟩,down s os fall⟩
  · rintro good ⟨s,ys,fall⟩
    exact good (cutFalling (relation ρ) z slice ys fall)

#print axioms reflectUpper
#print axioms retainOfClosed
#print axioms low

end LTF.Endpoint.OldRows
