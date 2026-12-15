import LTF.TOP3.ExternalOmega
import LTF.TOP3.Boundary
import LTF.TOP3.Separator
import LTF.TOP2.LanguageRank

/-!
# Restricting a reading to the represented row

Keep every label of a member. A copied label may be different from
the given label. The membership test and its existential change of
representative stay unchanged on the restricted domain.
-/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (un rel atUn atRel pop)
open LTF.TOP3.Separator (Obj Inside)
open LTF.B.ArithGraph (InOmega)
variable {M α : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {W : α}

def insideLevels (a : I.Levels) : I.Levels :=
  { a with upper := .and a.upper (.ex (.and (un 2 a.upper 0)
      (.and (rel 2 a.sim 0 1) (.ex (rel 3 a.copy 0 1))))) }

theorem insideAt (d : M) :
    sat (ext d ρ) (insideLevels a).upper ↔ sat (ext d ρ) a.upper ∧
      ∃ b, sat (ext b ρ) a.upper ∧ sat (ext b (ext d ρ)) a.sim ∧
        ∃ u, sat (ext u (ext b ρ)) a.copy := by
  simp only [insideLevels,sat_and,sat_ex,atUn 2,atRel 2,atRel 3,pop 0,pop 1,pop 2]
  <;> rfl

def restricted (R : Reading a ρ r) (h : R.Boundary W) :
    Reading (insideLevels a) ρ (Inside r W) where
  link d x := R.link d x.val
  onto x := R.onto x.val
  same hx hy := (R.same hx hy).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  mem hx hy := R.mem hx hy
  typed d := by
    rw [insideAt]
    constructor
    · rintro ⟨hd,b,hb,eq,u,test⟩
      obtain ⟨x,hx⟩ := (R.typed d).mp hd
      obtain ⟨y,hy⟩ := (R.typed b).mp hb
      have e := (R.same hy hx).mp eq
      subst y
      exact ⟨⟨x,(R.boundaryAt h x).mpr ⟨b,u,hy,test⟩⟩,hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨b,u,hy,test⟩ := (R.boundaryAt h x.val).mp x.property
      exact ⟨(R.typed d).mpr ⟨_,hx⟩,b,(R.typed b).mpr ⟨_,hy⟩,
        (R.same hy hx).mpr rfl,u,test⟩

theorem LabelMinimum.inside (small : LabelMinimum a ρ) :
    LabelMinimum (insideLevels a) ρ := by
  rintro p dp ⟨d,hd,yes⟩
  have check : Definable (fun x => sat (ext x ρ) (insideLevels a).upper ∧ p x) :=
    dp_and (upperDef (a := insideLevels a) (ρ := ρ)) dp
  obtain ⟨x,_,⟨hx,px⟩,lo⟩ := small _ check ⟨d,((insideAt d).mp hd).1,hd,yes⟩
  exact ⟨x,hx,px,fun b e hb pb => lo b e ((insideAt b).mp hb).1 ⟨hb,pb⟩⟩

theorem insideExtensional (cl : G.Closed r W)
    (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
    {x y : Obj r W} (h : ∀ z, Inside r W z x ↔ Inside r W z y) : x = y := by
  apply Subtype.ext
  apply extn
  exact fun z => ⟨fun hz => (h ⟨z,cl _ x.property _ hz⟩).mp hz,
    fun hz => (h ⟨z,cl _ y.property _ hz⟩).mpr hz⟩

theorem insidePut (B : TOP2.RankBound r W) (put : Critical.Adjoin r) :
    Critical.Adjoin (Inside r W) := by
  intro x y
  obtain ⟨z,hz⟩ := put x.val y.val
  obtain ⟨A,_,cl,hx,hy,sub⟩ := B.common _ _ x.property y.property
  have zw : r z W := by
    apply sub
    intro u hu
    rcases (hz u).mp hu with h|e
    · exact cl _ hx _ h
    · exact e.symm ▸ hy
  exact ⟨⟨z,zw⟩,fun u => (hz u.val).trans
    (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)⟩

private theorem emptyAt (cl : G.Closed r W) (x : Obj r W) :
    (∀ y, ¬ Inside r W y x) ↔ ∀ y, ¬ r y x.val :=
  ⟨fun h y hy => h ⟨y,cl _ x.property y hy⟩ hy,fun h y => h y.val⟩

private theorem succAt (cl : G.Closed r W) (x y : Obj r W) :
    B.IsSucc (Inside r W) x y ↔ B.IsSucc r x.val y.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      rcases (h ⟨z,cl _ y.property z hz⟩).mp hz with g|e
      · exact .inl g
      · exact .inr (congrArg Subtype.val e)
    · rintro (g|e)
      · exact (h ⟨z,cl _ x.property z g⟩).mpr (.inl g)
      · subst z
        exact (h x).mpr (.inr rfl)
  · exact fun h z => (h z.val).trans
      (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem insideOmega (B : TOP2.RankBound r W) (w : Obj r W)
    (nat : ∀ z, r z w.val ↔ InOmega r z) (x : Obj r W) :
    Inside r W x w ↔ InOmega (Inside r W) x := by
  constructor
  · intro h
    apply (Critical.natural x).mpr
    intro D first next
    apply (Critical.natural x.val).mp ((nat _).mp h) D.val
    · exact fun z hz => first ⟨z,B.empty z hz⟩ ((emptyAt B.closed _).mpr hz)
    · intro i hi j e
      have iw := B.closed _ D.property _ hi
      exact next ⟨i,iw⟩ hi ⟨j,B.successor i iw j e⟩ ((succAt B.closed _ _).mpr e)
  · intro h
    apply (Critical.natural x).mp h w
    · intro z hz
      exact (nat _).mpr ((Critical.natural z.val).mpr
        (fun s b _ => b z.val ((emptyAt B.closed z).mp hz)))
    · intro i hi j e
      have ni := (nat i.val).mp hi
      exact (nat _).mpr ((Critical.natural j.val).mpr
        (fun s b k => k _ ((Critical.natural i.val).mp ni s b k) _ ((succAt B.closed i j).mp e)))

#print axioms restricted
#print axioms LabelMinimum.inside
#print axioms insideOmega
end LTF.TOP3.Reading
