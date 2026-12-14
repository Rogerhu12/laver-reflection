import LTF.TOP3.FiniteLift

/-!
A graph obtained from the single restricted scan. All parameters of
the final table tests are among the names of the very same target.
The action on bottom representatives is retained for the fixed lower
rank bound.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G (Level W)
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
variable {M : Type} [Ops M] [IsPA M] {A : Family M} {m : M}

theorem Catalog.graphAt (C : A.Catalog (top m)) (O : A.Orbit (src m) (top m))
    (F : A.Forward (dst m)) (L : Level (A.rel (top m)))
    {a : I.Levels} {ρ : Fin 8 → M} (g : A.Guard (top m) a ρ) :
    let R := A.reading (top m) L g
    ∃ V Z e : L.World, ∃ f : L.World → L.World,
      (∀ X, L.mem X V ↔ ∃ x, A.cut (src m) x ∧ R.link x X) ∧
      (∀ X, L.mem X Z ↔ ∃ x, A.cut (dst m) x ∧ R.link x X) ∧
      L.mem V Z ∧
      (∃ d, R.link d Z ∧ ∀ x, L1.Rows.edge a ρ x d ↔
        A.cut (dst m) x ∧ sat (ext x ρ) a.upper) ∧ Maps L.mem e V Z ∧
      Seven.Tests L.mem Z f ∧ f V = Z ∧
      (∀ X, L.mem X V → Entry L.mem e X (f X)) ∧
      (∀ x, A.cut (num 0) x → ∀ X, R.link x X → f X = X) ∧
      (∀ x, A.cut (src m) x → ∀ X Y, R.link x X → R.link (A.h x) Y →
        Entry L.mem e X Y) := by
  let R := A.reading (top m) L g
  have D : A.Presents L R := presentsOn L g O.down
  have lower : ∀ x, A.cut (src m) x → A.cut (dst m) x :=
    A.riseAt O.rise (j := src m) (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
  have sd : le (src m) (dst m) := le_of_lt (lt_succ_self _)
  obtain ⟨b,bc,old⟩ := O.rowAt D (i := src m) sd
  let y : A.Tag (dst m) := ⟨b,bc⟩
  have nextRow := (O.rowStep D (le_refl _) bc old).2
  let u := F.inc y
  let v := F.jump y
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
  have reach (X : L.World) (e : L.mem X Z) : F.Reached L X := by
    obtain ⟨x,l,_,w,k⟩ := (zr X).mp e
    exact ⟨⟨x,l⟩,w,k⟩
  obtain ⟨f,move⟩ := F.action L
  have low (x : A.Tag (top m)) (e : A.rel (top m) x u) : A.cut (dst m) x.val :=
    lower _ (((ue x).mp e).1)
  let B := A.Moving (top m)
  have total (x : A.Tag (top m)) (e : A.rel (top m) x u) : ∃ w, B x w :=
    ⟨F.jump ⟨x.val,low x e⟩,rfl⟩
  have image (x w : A.Tag (top m)) (e : A.rel (top m) x u) (b : B x w) :
      A.rel (top m) w v := by
    have eq : w = F.jump ⟨x.val,low x e⟩ := Subtype.ext b
    subst w
    exact F.edge _ _ (low x e) y.property e
  have acts (x w : A.Tag (top m)) (e : A.rel (top m) x u) (b : B x w) :
      L.cls w (hv.down (image x w e b) L.toRows) =
        f (L.cls x (hu.down e L.toRows)) := by
    have eq : w = F.jump ⟨x.val,low x e⟩ := Subtype.ext b
    subst w
    exact (move ⟨x.val,low x e⟩ (hu.down e L.toRows)).symm
  obtain ⟨e,map,read⟩ := L.restriction hu hv B f total image acts (A.sliceAt C.high (C.graph u))
  have maps : Maps L.mem e V Z := by
    refine ⟨⟨map.1,?_⟩,map.2.2⟩
    intro X inside
    obtain ⟨z,zx,one⟩ := map.2.1 X inside
    exact ⟨z,zx,fun w d => (one w d).symm⟩
  have down := A.downAt O.down (j := dst m) (le_of_lt (lt_succ_self _))
  have vz : L.mem V Z := (zr _).mpr ⟨y.val,y.property,u.property,hu,rfl⟩
  refine ⟨V,Z,e,f,vr,zr,vz,⟨v.val,⟨v.property,hv,rfl⟩,nextRow.2⟩,maps,
    F.tests L move down reach,move y hu,?_,?_,?_⟩
  · exact fun X hX => (read _ _).mpr ⟨hX,rfl⟩
  · rintro x hx X ⟨xc,xw,rfl⟩
    have lo := A.inclAt O.rise (zero_le (dst m))
      (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) x hx
    let z : A.Tag (dst m) := ⟨x,lo⟩
    have eq : F.jump z = F.inc z := Subtype.ext (A.fixed x hx)
    refine (move z xw).trans (L.eq_cls.mpr ?_)
    rw [eq]
    exact L.refl _
  · rintro x hx X Y ⟨xc,xw,rfl⟩ ⟨yc,yw,rfl⟩
    exact (read _ _).mpr ⟨(vr _).mpr ⟨x,hx,xc,xw,rfl⟩,
      (move ⟨x,lower _ hx⟩ xw).symm⟩

#print axioms Catalog.graphAt
end LTF.TOP3.Offset.Family
