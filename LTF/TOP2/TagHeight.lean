import LTF.TOP2.TagProjection

/-!
# Height of a projected guarded row

Every member of a projected row has a representative at a common
internal level. This property of a level is arithmetically definable.
If every member belongs to a further member of the row, its least
such level must be zero. A second application of the same argument
then supplies numeric representatives for all members.

The argument also works after restricting to a definable subdomain
of the old names. It uses the projected edge at any chosen parent.
-/
namespace LTF.TOP2.TagHeight
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.E.Coded.PAQuery (least_hit)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.TOP2.TagLevel (reader Level named)
open LTF.TOP2.TagTest (Tag rel)
open LTF.TOP2.TagProjection (Projects)

variable {M : Type} [Ops M] {β : Type} {s : β → β → Prop}

abbrev raw (f : Form 10) (T : Form 11) (ρ : Fin 8 → M) (U : M → Prop) :=
  rel U (GuardCut.edge f (Intersections.combine f reader T) ρ)

variable (f : Form 10) (T : Form 11) (ρ : Fin 8 → M)
  {U : M → Prop} (domain : Form 9) (atDomain : ∀ x, sat (ext x ρ) domain ↔ U x)
  {π : Tag U → β} (H : Projects (raw f T ρ U) s π)

include atDomain H in
private theorem equality :
    ∃ S : M → M → Prop, Definable₂ S ∧
      ∀ x y : Tag U, S x.val y.val ↔ π x = π y := by
  let E := (Guard.guarded f (Intersections.combine f reader T)).edge
  let B := Interface.Tag.padded domain E
  let a := TagTest.levels domain B
  have fit : TagTest.Fits domain E ρ U
      (GuardCut.edge f (Intersections.combine f reader T) ρ) :=
    ⟨atDomain,fun _ _ => Iff.rfl⟩
  have C := Interface.Tag.component (a := a) (U := domain) (E := E) rfl fit
  refine ⟨fun x y => sat (ext x (ext y ρ)) (Endpoint.Raw.sim B),
    LabelProfiles.binary (Endpoint.Raw.sim B) ρ,fun x y => ?_⟩
  exact (LV.simAt B ρ x.val y.val).trans ((C.similar x y).trans (H.same x y))

variable [IsPA M] (old : ∀ x, U x → TagCut.prior f reader ρ x)
  (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))

/-- This bound is on one representative per class, even if the same
class also has names at arbitrarily high levels. -/
def Bound (f : Form 10) (ρ : Fin 8 → M) {U : M → Prop}
    (s : β → β → Prop) (π : Tag U → β) (V : β) (k : M) :=
  ∀ X, s X V → ∃ x : Tag U, π x = X ∧ Level (TagCut.prior f reader ρ) k x.val

include atDomain H old hp in
private theorem boundDef (v : Tag U) :
    Definable (Bound f ρ s π (π v)) := by
  obtain ⟨S,dS,eqv⟩ := equality f T ρ domain atDomain H
  let E := GuardCut.edge f (Intersections.combine f reader T) ρ
  let L := fun x k => GuardCut.edge f reader ρ x (named p k)
  have dU : Definable U := by
    have h : U = fun x => sat (ext x ρ) domain :=
      funext fun x => propext (atDomain x).symm
    rw [h]
    exact I.Translate.PAInd.definableAt ρ domain
  have dE : Definable₂ E :=
    LabelProfiles.binary (Guard.guarded f (Intersections.combine f reader T)).edge ρ
  have dL : Definable₂ L := by
    let c := pair p (TagFresh.tail (num 0 : M))
    have lifted := app₂ (n := 2) (R := GuardCut.edge f reader ρ)
      (f := fun e => e 0) (g := fun e => pair c (pair (num 2) (e 1)))
      (LabelProfiles.binary (Guard.guarded f reader).edge ρ) (dt_var 0)
      (dt_pair (dt_const c) (dt_pair (dt_const (num 2)) (dt_var 1)))
    exact lifted
  let D := fun k => ∀ x, U x → E x v.val → ∃ y, U y ∧ S y x ∧ L y k
  have dD : Definable D := by
    exact dp_all (R := fun e : Fin 1 → M => fun x =>
        U x → E x v.val → ∃ y, U y ∧ S y x ∧ L y (e 0))
      (dp_imp (app₁ dU (dt_var 0)) (dp_imp (app₂ dE (dt_var 0) (dt_const v.val))
        (dp_ex (R := fun e : Fin 2 → M => fun y => U y ∧ S y (e 0) ∧ L y (e 1))
          (dp_and (app₁ dU (dt_var 0)) (dp_and
            (app₂ dS (dt_var 0) (dt_var 1)) (app₂ dL (dt_var 0) (dt_var 2)))))))
  have eq : Bound f ρ s π (π v) = D := by
    funext k
    apply propext
    constructor
    · intro b x hx xv
      let a : Tag U := ⟨x,hx⟩
      obtain ⟨y,ya,low⟩ := b (π a) (H.edge (x := a) (y := v) xv)
      exact ⟨y.val,y.property,(eqv y a).mpr ya,
        (TagLevel.read f ρ p hp k y.val).mpr ⟨old y.val y.property,low⟩⟩
    · intro d X e
      obtain ⟨a,av,rfl⟩ := (H.mem X v).mp e
      obtain ⟨y,hy,ya,hit⟩ := d a.val a.property av
      exact ⟨⟨y,hy⟩,(eqv ⟨y,hy⟩ a).mp ya,((TagLevel.read f ρ p hp k y).mp hit).2⟩
  rw [eq]
  exact dD

include atDomain H old tr hp in
theorem numeric (V : β) (grow : ∀ X, s X V → ∃ Y, s Y V ∧ s X Y) :
    ∀ X, s X V → ∃ x : Tag U, π x = X ∧ ∃ n, x.val = pair (num 0) n := by
  obtain ⟨v,rfl⟩ := H.onto V
  have bound : Bound f ρ s π (π v) v.val := by
    intro X e
    obtain ⟨x,xv,rfl⟩ := (H.mem X v).mp e
    exact ⟨x,rfl,TagLevel.down f T ρ tr (x := x.val)
      (old v.val v.property) (TagLevel.atSelf _ _) xv⟩
  have lower {k : M} (b : Bound f ρ s π (π v) k) (X : β) (e : s X (π v)) :
      ∃ x : Tag U, π x = X ∧ ((∃ n, x.val = pair (num 0) n) ∨
        ∃ j, lt j k ∧ Level (TagCut.prior f reader ρ) j x.val) := by
    obtain ⟨Y,yv,xy⟩ := grow X e
    obtain ⟨y,rfl,low⟩ := b Y yv
    obtain ⟨x,hit,rep⟩ := (H.mem X y).mp xy
    exact ⟨x,rep,TagLevel.descend f T ρ tr (x := x.val) (old y.val y.property) low hit⟩
  obtain ⟨k,b,minimal⟩ := least_hit (boundDef f T ρ domain atDomain H old p hp v) bound
  rcases zero_or_succ k with rfl|⟨j,rfl⟩
  · intro X e
    obtain ⟨x,rep,n|⟨i,small,_⟩⟩ := lower b X e
    · exact ⟨x,rep,n⟩
    · exact (not_lt_zero i small).elim
  · exfalso
    apply minimal j (lt_succ_self _)
    intro X e
    obtain ⟨x,rep,⟨n,h⟩|⟨i,small,low⟩⟩ := lower b X e
    · refine ⟨x,rep,?_⟩
      rw [h]
      exact TagLevel.number _ _ _
    · exact ⟨x,rep,TagLevel.mono (lt_succ.mp small) low⟩

include atDomain H old tr hp in
/-- A rank bound contains the singleton of the singleton of zero.
It is nonempty and omits zero, whereas every nonempty numeric row
contains zero. -/
theorem noRank (zero : U (pair (num 0) (num 0))) (rows : G.Rows s)
    (V : β) (rank : RankBound s V) : False := by
  have grow (X : β) (hx : s X V) : ∃ Y, s Y V ∧ s X Y := by
    obtain ⟨A,hA,_,xa,_⟩ := rank.common X X hx hx
    exact ⟨A,hA,xa⟩
  let z : Tag U := ⟨_,zero⟩
  let o := Intersections.combine f reader T
  have empty : G.EmptyAt s (π z) := by
    apply H.empty
    intro x hit
    obtain ⟨i,_,bad⟩ := (TagLevel.underNumber f o ρ x.val (num 0)).mp hit
    exact not_lt_zero i bad
  obtain ⟨a,one⟩ := rows.two (π z) (π z)
  obtain ⟨b,two⟩ := rows.two a a
  have za := (one (π z)).mpr (.inl rfl)
  have ab := (two a).mpr (.inl rfl)
  have av := rank.doubleton (rank.empty _ empty) (rank.empty _ empty) one
  have bv := rank.doubleton av av two
  obtain ⟨y,rfl,n,yn⟩ := numeric f T ρ domain atDomain H old tr p hp V grow b bv
  obtain ⟨x,hit,_⟩ := (H.mem a y).mp ab
  have read (w : Tag U) :
      raw f T ρ U w y ↔ ∃ i, w.val = pair (num 0) i ∧ lt i n := by
    unfold raw rel
    rw [yn]
    exact TagLevel.underNumber f o ρ w.val n
  obtain ⟨i,_,low⟩ := (read x).mp hit
  have zy := H.edge ((read z).mpr ⟨num 0,rfl,lt_of_le_of_lt (zero_le i) low⟩)
  have eq : π z = a := ((two (π z)).mp zy).elim id id
  rw [← eq] at za
  exact empty (π z) za

#print axioms numeric
#print axioms noRank
end LTF.TOP2.TagHeight
