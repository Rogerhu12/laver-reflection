import LTF.TOP2.TagReads
import LTF.TOP2.LanguageScan

/-!
# Bisimulation on the certified labels

A coded witness can be reversed by reversing its two coordinates.
To compose two witnesses, keep a profile bound for both and move
the intermediate label within its profile class. This preserves
both equality comparisons, including when the intermediate label
coincides with one endpoint. The scan construction then codes the
new relation inside a closed cover of the original endpoints.
-/
namespace LTF.TOP2.TagRel
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.TOP2.TagReads (Node R Same)

variable {α : Type} {E : α → α → Prop} {x y a b : α}

private theorem reversed (h : x = y ↔ a = b) : y = x ↔ b = a :=
  ⟨fun e => (h.mp e.symm).symm,fun e => (h.mpr e.symm).symm⟩

/-- The old middle point is now the first endpoint. Transfer it to
the former first endpoint unless that point is also occupied. -/
private theorem vacated (eqv : Equivalence E) (xa : E x a) (yb : E y b)
    (same : x = y ↔ a = b) (ax : a ≠ x) (ay : a ≠ y) :
    ∃ w, E a w ∧ w ≠ a ∧ w ≠ b := by
  by_cases xb : x = b
  · have xy : E x y := by
      rw [xb]
      exact eqv.symm yb
    refine ⟨y,eqv.trans (eqv.symm xa) xy,Ne.symm ay,?_⟩
    intro e
    exact ax ((same.mp (xb.trans e.symm)).trans xb.symm)
  · exact ⟨x,eqv.symm xa,Ne.symm ax,xb⟩

theorem middle (eqv : Equivalence E) (xa : E x a) (yb : E y b)
    (same : x = y ↔ a = b) (z : α) :
    ∃ w, E z w ∧ (x = z ↔ a = w) ∧ (z = y ↔ w = b) := by
  by_cases zx : z = x
  · subst z
    exact ⟨a,xa,⟨fun _ => rfl,fun _ => rfl⟩,same⟩
  by_cases zy : z = y
  · subst z
    exact ⟨b,yb,same,⟨fun _ => rfl,fun _ => rfl⟩⟩
  have away : ∃ w, E z w ∧ w ≠ a ∧ w ≠ b := by
    by_cases za : z = a
    · subst z
      exact vacated eqv xa yb same zx zy
    by_cases zb : z = b
    · subst z
      obtain ⟨w,h,wb,wa⟩ := vacated eqv yb xa (reversed same) zy zx
      exact ⟨w,h,wa,wb⟩
    exact ⟨z,eqv.refl z,za,zb⟩
  obtain ⟨w,h,wa,wb⟩ := away
  exact ⟨w,h,iff_of_false (Ne.symm zx) (Ne.symm wa),iff_of_false zy wb⟩

private theorem changeMiddle (eqv : Equivalence E) (A B : α → α → Prop)
    (left : ∀ u v i j, E u i → E v j → (u = v ↔ i = j) → (A u v ↔ A i j))
    (right : ∀ u v i j, E u i → E v j → (u = v ↔ i = j) → (B u v ↔ B i j))
    (xa : E x a) (yb : E y b) (same : x = y ↔ a = b) :
    (∃ z, A x z ∧ B z y) → ∃ w, A a w ∧ B w b := by
  rintro ⟨z,xz,zy⟩
  obtain ⟨w,zw,h,k⟩ := middle eqv xa yb same z
  exact ⟨w,(left x z a w xa zw h).mp xz,(right z y w b zw yb k).mp zy⟩

variable {M : Type} [Ops M] [IsPA M] (f : Form 10) (ρ : Fin 8 → M)
  (tr : sat ρ trial5.lift.lift.lift) (p : M)
  (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

omit [IsPA M] in
private theorem sameEquiv (d : M) : Equivalence (Same f ρ d) :=
  ⟨fun _ _ _ => Iff.rfl,fun {_ _} h i hi => (h i hi).symm,
    fun {_ _ _} h k i hi => (h i hi).trans (k i hi)⟩

include tr hp pos in
/-- One bound works for all four endpoints and every possible
intermediate name, regardless of its arithmetic size. -/
theorem compositeSupport (q w : Node f ρ) :
    ∃ d, ∀ x y a b : Node f ρ, Same f ρ d x a → Same f ρ d y b → (x = y ↔ a = b) →
      ((∃ z, G.Reads (R f ρ) q x z ∧ G.Reads (R f ρ) w z y) ↔
       (∃ z, G.Reads (R f ρ) q a z ∧ G.Reads (R f ρ) w z b)) := by
  obtain ⟨i,u⟩ := TagReads.support f ρ tr p hp pos q
  obtain ⟨j,v⟩ := TagReads.support f ρ tr p hp pos w
  let d := add i j
  have eqv := sameEquiv f ρ d
  have atI {s t : Node f ρ} (h : Same f ρ d s t) : Same f ρ i s t :=
    fun k hk => h k (lt_of_lt_of_le hk (le_add_right i j))
  have atJ {s t : Node f ρ} (h : Same f ρ d s t) : Same f ρ j s t :=
    fun k hk => h k (lt_of_lt_of_le hk (le_add_left i j))
  have go (x y a b : Node f ρ) (xa : Same f ρ d x a)
      (yb : Same f ρ d y b) (same : x = y ↔ a = b) :=
    changeMiddle eqv (G.Reads (R f ρ) q) (G.Reads (R f ρ) w)
      (fun x y a b h k => u x y a b (atI h) (atI k))
      (fun x y a b h k => v x y a b (atJ h) (atJ k)) xa yb same
  exact ⟨d,fun x y a b h k e => ⟨go x y a b h k e,
    go a b x y (eqv.symm h) (eqv.symm k) e.symm⟩⟩

include tr hp pos in
theorem refl (x : Node f ρ) : G.Sim (R f ρ) x x := by
  have d : Definable₂ (fun i j : M => i = j) := dp_eq (dt_var 0) (dt_var 1)
  have cut (t : Node f ρ) :=
    Scan.slice f ρ tr p hp pos t Eq d
      (fun _ _ => ⟨Subtype.ext,congrArg Subtype.val⟩) (num 0) (fun _ _ _ _ _ _ h => h)
  have rows := TagAdmit.rows f (TagReads.test f) ρ tr p hp pos
  refine G.bis_local (R := Eq) rows cut ?_ (Eq.refl x)
  rintro a _ rfl
  exact ⟨fun u e => ⟨u,e,rfl⟩,fun u e => ⟨u,e,rfl⟩⟩

include tr hp pos in
theorem symm {x y : Node f ρ} (h : G.Sim (R f ρ) x y) : G.Sim (R f ρ) y x := by
  obtain ⟨q,bis,hit⟩ := h
  obtain ⟨B,dB,agree⟩ := TagReads.represented f ρ p hp q
  obtain ⟨d,stable⟩ := TagReads.support f ρ tr p hp pos q
  let A := fun u v => G.Reads (R f ρ) q v u
  have da : Definable₂ (fun i j => B j i) := app₂ dB (dt_var 1) (dt_var 0)
  have cut (t : Node f ρ) :=
    Scan.slice f ρ tr p hp pos t A da (fun u v => agree v u) d
      (fun u v i j ui vj e => stable v u j i vj ui (reversed e))
  have rows := TagAdmit.rows f (TagReads.test f) ρ tr p hp pos
  refine G.bis_local (R := A) rows cut ?_ hit
  intro u v vu
  have m := bis v u vu
  exact ⟨m.2,m.1⟩

include tr hp pos in
theorem trans {x y z : Node f ρ}
    (h : G.Sim (R f ρ) x y) (k : G.Sim (R f ρ) y z) : G.Sim (R f ρ) x z := by
  obtain ⟨q,bis,hit⟩ := h
  obtain ⟨w,other,hitW⟩ := k
  obtain ⟨B,dB,readB⟩ := TagReads.represented f ρ p hp q
  obtain ⟨C,dC,readC⟩ := TagReads.represented f ρ p hp w
  let A := fun u v => ∃ m, G.Reads (R f ρ) q u m ∧ G.Reads (R f ρ) w m v
  let U := TagAdmit.Admit f (TagReads.test f) ρ
  let D := fun i j => ∃ m, U m ∧ B i m ∧ C m j
  have du : Definable U := TagAdmit.admitDef f (TagReads.test f) ρ
  have dD : Definable₂ D := by
    exact dp_ex (R := fun e : Fin 2 → M => fun m => U m ∧ B (e 0) m ∧ C m (e 1))
      (dp_and (app₁ du (dt_var 0)) (dp_and
        (app₂ dB (dt_var 1) (dt_var 0)) (app₂ dC (dt_var 0) (dt_var 2))))
  have agree (u v : Node f ρ) : D u.val v.val ↔ A u v := by
    constructor
    · rintro ⟨m,hm,left,right⟩
      exact ⟨⟨m,hm⟩,(readB u ⟨m,hm⟩).mp left,(readC ⟨m,hm⟩ v).mp right⟩
    · rintro ⟨m,left,right⟩
      exact ⟨m.val,m.property,(readB u m).mpr left,(readC m v).mpr right⟩
  obtain ⟨d,stable⟩ := compositeSupport f ρ tr p hp pos q w
  have cut (t : Node f ρ) := Scan.slice f ρ tr p hp pos t A dD agree d stable
  have rows := TagAdmit.rows f (TagReads.test f) ρ tr p hp pos
  refine G.bis_local (R := A) rows cut ?_ ⟨y,hit,hitW⟩
  rintro u v ⟨m,left,right⟩
  constructor
  · intro a au
    obtain ⟨b,bm,ab⟩ := (bis u m left).1 a au
    obtain ⟨c,cv,bc⟩ := (other m v right).1 b bm
    exact ⟨c,cv,b,ab,bc⟩
  · intro c cv
    obtain ⟨b,bm,bc⟩ := (other m v right).2 c cv
    obtain ⟨a,au,ab⟩ := (bis u m left).2 b bm
    exact ⟨a,au,b,ab,bc⟩

include tr hp pos in
theorem equivalence : Equivalence (G.Sim (R f ρ)) :=
  ⟨refl f ρ tr p hp pos,symm f ρ tr p hp pos,trans f ρ tr p hp pos⟩

#print axioms middle
#print axioms compositeSupport
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms equivalence
end LTF.TOP2.TagRel
