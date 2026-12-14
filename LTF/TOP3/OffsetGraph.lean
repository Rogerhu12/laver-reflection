import LTF.TOP3.Assembly
import LTF.TOP3.OffsetTests
import LTF.TOP3.OffsetRows
import LTF.G.Graph

/-!
# The two boundaries and their graph at an internal height

For the original argument m the source represents cut S m, the target
represents cut S (S m), and both live in cut S (S (S m)).
Only the ambient quotient is used. A pair record is requested locally
on each bounding row, just as for the ordinary tests.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G (W Scan Slice Level Pure)
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
variable {M : Type} [Ops M] (A : Family M)

def NamedAt (i : M) (P : A.Tag i → Prop) :=
  ∀ a : A.Tag i, ∃ q : M, ∀ z : A.Tag i, A.rel i z a → (A.test q z.val ↔ P z)

theorem sliceAt {i : M} (rows : A.Rows i) {P : A.Tag i → Prop}
    (named : A.NamedAt i P) : Slice (A.rel i) P := by
  intro a
  obtain ⟨q,test⟩ := named a
  obtain ⟨b,hb,e⟩ := rows q a.val a.property
  refine ⟨⟨b,hb⟩,fun z => (e z.val).trans ?_⟩
  exact ⟨fun h => ⟨h.1,(test z h.1).mp h.2⟩,
    fun h => ⟨h.1,(test z h.1).mpr h.2⟩⟩

def Moving (i : M) (x y : A.Tag i) := y.val = A.h x.val

abbrev src (m : M) := S m
abbrev dst (m : M) := S (src m)
abbrev top (m : M) := S (dst m)

/-- Shift instances are named one by one. The separate code clauses
only concern the ambient raw relation and the scan of the raw shift.
They need not name any satisfaction relation of a quotient. -/
structure Recipe (A : Family M) (m : M) : Prop where
  first : ∀ a p, A.Moves (num 0) row p (fun _ => a)
  advance : ∀ j, lt j (top m) → A.Moves j extendRow (num 0) (fun _ => num 0)
  orbit : A.Orbit (src m) (top m)
  tests : A.Gates (dst m)
  code : ∀ P : A.Tag (top m) → Prop, Pure (A.rel (top m)) id P → A.NamedAt (top m) P
  mark : A.NamedAt (top m) (Scan (A.rel (top m)) (A.Moving (top m)))

namespace Recipe
variable [IsPA M] {A} {m : M}

theorem highRows (p : A.Recipe m) : A.Rows (top m) :=
  A.subrow _ p.first p.advance

theorem highCuts (p : A.Recipe m) : G.Comprehension (A.rel (top m)) :=
  fun P d => A.sliceAt p.highRows (p.code P d)

section Separation
open LTF.B.ZFHelpers
open LTF.B.Fm (setAt)
variable {α Γ : Type} {r : α → α → Prop}

private theorem bindRaw {p : B.Fm} (v : B.Valid r p) (k : Nat) :
    B.Valid r (bindBelow p k) := by
  induction k with
  | zero => exact v
  | succ k ih =>
    intro θ
    rw [bindBelow]
    split
    · exact fun x => ih (setAt θ k x)
    · exact ih θ

/-- The closure and the two temporary variables are those of the
original pure set axiom. No restriction is placed on the other names. -/
private theorem validOfSlices (p : B.Fm)
    (slices : ∀ θ, G.Slice r (fun X => LTF.B.Fm.Holds r (setAt θ 0 X) p)) :
    B.Valid r (B.ZAx.sep p).form := by
  change B.Valid r (bindBelow (separation p) (span (separation p)))
  apply bindRaw
  intro θ
  let a := span p + 2
  let b := a + 1
  change ∀ D : α, LTF.B.Fm.Holds r (setAt θ a D) (exF b
    (.all 0 (iffF (.mem 0 b) (andF (.mem 0 a) p))))
  intro D
  obtain ⟨Y,row⟩ := slices θ D
  rw [B.holds_exF]
  refine ⟨Y,?_⟩
  intro x
  let τ := setAt (setAt θ a D) b Y
  change LTF.B.Fm.Holds r (setAt τ 0 x) (iffF (.mem 0 b) (andF (.mem 0 a) p))
  rw [B.holds_iffF,B.holds_andF]
  have ha : a ≠ 0 := by unfold a; omega
  have hb : b ≠ 0 := by unfold b; omega
  have hab : a ≠ b := by unfold b; omega
  have d : setAt τ 0 x a = D := by simp [τ,setAt,ha,hab]
  have f : setAt τ 0 x b = Y := by simp [τ,setAt,hb]
  change r x (setAt τ 0 x b) ↔
    r x (setAt τ 0 x a) ∧ LTF.B.Fm.Holds r (setAt τ 0 x) p
  rw [d,f]
  refine (row x).trans (and_congr Iff.rfl (B.Fm.holds_congr p ?_))
  intro i hi
  have small : i < span p := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [above ge] at hi
    contradiction
  have ia : i ≠ a := by unfold a; omega
  have ib : i ≠ b := by unfold b a; omega
  simp only [τ,setAt,ite_eq_right ib,ite_eq_right ia]


private theorem pureHolds (r : α → α → Prop) (p : B.Fm) (v : Γ → Nat → α)
    (hv : ∀ i, G.Var id (fun z => v z i)) :
    Pure r id (fun z => LTF.B.Fm.Holds r (v z) p) := by
  induction p generalizing Γ with
  | eq x y => exact Pure.eq (hv x) (hv y)
  | mem x y => exact Pure.mem (hv x) (hv y)
  | neg p ih => exact .neg (ih v hv)
  | imp p q ih jh => exact .imp (ih v hv) (jh v hv)
  | all x p ih =>
    change Pure r id (fun z => ∀ u, LTF.B.Fm.Holds r (setAt (v z) x u) p)
    apply Pure.all
    apply ih (fun z : α × Γ => setAt (v z.2) x z.1)
    intro i
    by_cases e : i = x
    · simp only [setAt,if_pos e]
      exact .top
    · simp only [setAt,if_neg e]
      exact .wk (hv i)

/-- This is raw separation, before passing to equivalence classes. -/
theorem highSeparation (p : A.Recipe m) (q : B.Fm) :
    B.Valid (A.rel (top m)) (B.ZAx.sep q).form := by
  apply validOfSlices
  intro θ
  apply p.highCuts
  apply pureHolds _ q (fun z => setAt θ 0 z)
  intro i
  by_cases e : i = 0
  · simp only [setAt,if_pos e]
    exact .root
  · simp only [setAt,if_neg e]
    exact .param (θ i)

end Separation

theorem lower (p : A.Recipe m) (x : M) (l : A.cut (src m) x) : A.cut (dst m) x :=
  A.riseAt p.orbit.rise (j := src m) (le_of_lt (lt_trans (lt_succ_self _)
    (lt_succ_self _))) x l

theorem restrictPair (p : A.Recipe m) (a : A.Tag (top m)) :
    Slice (A.rel (top m)) (Scan (A.rel (top m))
      (Level.RecordPart (A.rel (top m)) a (A.Moving (top m)))) := by
  let r := A.rel (top m)
  let P := fun q => ∃ x y, r x a ∧ G.OP r x y q
  have pure : G.Pure r id P := by
    unfold P
    apply Pure.ex
    apply Pure.ex
    exact .both (.mem (.wk .top) (.param a)) (Pure.op (.wk .top) .top (.wk (.wk .root)))
  intro b
  obtain ⟨q,hq⟩ := A.sliceAt p.highRows p.mark b
  obtain ⟨u,hu⟩ := p.highCuts P pure q
  refine ⟨u,fun z => (hu z).trans ?_⟩
  constructor
  · rintro ⟨d,x,y,xa,xy⟩
    obtain ⟨e,v,w,h,vw⟩ := (hq z).mp d
    obtain ⟨k,_⟩ := G.op_unique (r := r) (x := x) (y := y) (a := v) (b := w)
      (p := z) xy vw
    exact ⟨e,v,w,⟨k ▸ xa,h⟩,vw⟩
  · rintro ⟨e,x,y,⟨xa,h⟩,xy⟩
    exact ⟨(hq z).mpr ⟨e,x,y,h,xy⟩,x,y,xa,xy⟩

theorem rawRange (p : A.Recipe m) {a : I.Levels} {ρ : Fin 8 → M}
    {L : G.Level (A.rel (top m))} {R : Reading a ρ L.mem}
    (D : A.Presents L R) :
    ∃ y : A.Tag (dst m), Unit.Row a ρ (A.cut (src m)) y.val ∧
      Unit.Row a ρ (A.cut (dst m)) (A.h y.val) := by
  have sd : le (src m) (dst m) := le_of_lt (lt_succ_self _)
  obtain ⟨y,c,h⟩ := p.orbit.rowAt D (i := src m) sd
  exact ⟨⟨y,c⟩,h,(p.orbit.rowStep D (le_refl _) c h).2⟩

end Recipe

variable [IsPA M]

/-- This reading and the final table construction share the same graph.
For m = ρ 0, the ambient index is exactly the original height. -/
theorem output (m : M) (L : G.Level (A.rel (top m)))
    {a : I.Levels} {ρ : Fin 8 → M} (g : A.Guard (top m) a ρ)
    (p : A.Recipe m) :
    let R := A.reading (top m) L g
    ∃ V Z e : L.World,
      (∀ X, L.mem X V ↔ ∃ x, A.cut (src m) x ∧ R.link x X) ∧
      (∀ X, L.mem X Z ↔ ∃ x, A.cut (dst m) x ∧ R.link x X) ∧
      (∃ c, A.cut (dst m) c ∧ R.link c V) ∧
      (∃ d, R.link d Z ∧ ∀ x, L1.Rows.edge a ρ x d ↔
        A.cut (dst m) x ∧ sat (ext x ρ) a.upper) ∧ Maps L.mem e V Z ∧
      Staged.Data L.mem V Z e ∧
      (∀ x, A.cut (src m) x → ∀ X Y, R.link x X → R.link (A.h x) Y →
        Entry L.mem e X Y) := by
  let R := A.reading (top m) L g
  have D : A.Presents L R := presentsOn L g p.orbit.down
  obtain ⟨y,old,nextRow⟩ := p.rawRange D
  let u := p.tests.inc y
  let v := p.tests.jump y
  have exactRow {c : M} (z : A.Tag (top m))
      (b : Unit.Row a ρ (A.cut c) z.val) (x : A.Tag (top m)) :
      A.rel (top m) x z ↔ A.cut c x.val ∧ W (A.rel (top m)) x := by
    have well : sat (ext x.val ρ) a.upper ↔ W (A.rel (top m)) x :=
      (D.typed x.val).trans ⟨fun ⟨_,k⟩ => k,fun k => ⟨x.property,k⟩⟩
    exact (D.edgeAt _ z.property x.val).symm.trans
      ((b.2 x.val).trans (and_congr Iff.rfl well))
  have ue := exactRow (c := src m) u old
  have ve := exactRow (c := dst m) v nextRow
  have hu : W (A.rel (top m)) u := W.up (fun x e => ((ue x).mp e).2)
  have hv : W (A.rel (top m)) v := W.up (fun x e => ((ve x).mp e).2)
  let V := L.cls u hu
  let Z := L.cls v hv
  have readsCut {c : M} {z : A.Tag (top m)} (hz : W (A.rel (top m)) z)
      (exactRow : ∀ x, A.rel (top m) x z ↔ A.cut c x.val ∧ W (A.rel (top m)) x)
      (X : L.World) : L.mem X (L.cls z hz) ↔ ∃ x, A.cut c x ∧ R.link x X := by
    constructor
    · intro e
      obtain ⟨x,hx,b,k⟩ := L.mem_cls.mp e
      exact ⟨x.val,((exactRow x).mp b).1,x.property,hx,k⟩
    · rintro ⟨x,l,hx,w,k⟩
      exact L.mem_cls.mpr ⟨⟨x,hx⟩,w,(exactRow _).mpr ⟨l,w⟩,k⟩
  have vr := readsCut (c := src m) hu ue
  have zr := readsCut (c := dst m) hv ve
  have reach (X : L.World) (e : L.mem X Z) : p.tests.Reached L X := by
    obtain ⟨x,l,_,w,k⟩ := (zr X).mp e
    exact ⟨⟨x,l⟩,w,k⟩
  obtain ⟨f,move⟩ := p.tests.action L
  have low (x : A.Tag (top m)) (e : A.rel (top m) x u) : A.cut (dst m) x.val :=
    p.lower _ (((ue x).mp e).1)
  let B := A.Moving (top m)
  have total (x : A.Tag (top m)) (e : A.rel (top m) x u) : ∃ w, B x w :=
    ⟨p.tests.jump ⟨x.val,low x e⟩,rfl⟩
  have image (x w : A.Tag (top m)) (e : A.rel (top m) x u) (b : B x w) :
      A.rel (top m) w v := by
    have eq : w = p.tests.jump ⟨x.val,low x e⟩ := Subtype.ext b
    subst w
    exact (p.tests.edge x.val y.val).mp e
  have acts (x w : A.Tag (top m)) (e : A.rel (top m) x u) (b : B x w) :
      L.cls w (hv.down (image x w e b) L.toRows) =
        f (L.cls x (hu.down e L.toRows)) := by
    have eq : w = p.tests.jump ⟨x.val,low x e⟩ := Subtype.ext b
    subst w
    exact (move ⟨x.val,low x e⟩ (hu.down e L.toRows)).symm
  obtain ⟨e,map,read⟩ := L.restriction hu hv B f total image acts (p.restrictPair u)
  have maps : Maps L.mem e V Z := by
    refine ⟨⟨map.1,?_⟩,map.2.2⟩
    intro X inside
    obtain ⟨z,zx,one⟩ := map.2.1 X inside
    exact ⟨z,zx,fun w d => (one w d).symm⟩
  have data : Staged.Data L.mem V Z e := by
    refine ⟨fun {_ _} h => L.extensional h,TOP2.Quotient.separationValid L p.highCuts,
      TOP2.Quotient.foundation L p.highCuts,(TOP2.Quotient.rows L p.highCuts).op,
      f,p.tests.tests L move reach,?_,move y hu⟩
    exact fun X inside => (read X (f X)).mpr ⟨inside,rfl⟩
  refine ⟨V,Z,e,vr,zr,⟨y.val,y.property,u.property,hu,rfl⟩,
    ⟨v.val,⟨v.property,hv,rfl⟩,nextRow.2⟩,maps,data,?_⟩
  rintro x hx X Y ⟨xc,xw,rfl⟩ ⟨yc,yw,rfl⟩
  exact (read _ _).mpr ⟨(vr _).mpr ⟨x,hx,xc,xw,rfl⟩,
    (move ⟨x,p.lower _ hx⟩ xw).symm⟩


#print axioms Recipe.highSeparation
#print axioms Recipe.restrictPair
#print axioms output
end LTF.TOP3.Offset.Family
