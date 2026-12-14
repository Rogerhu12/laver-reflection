import LTF.TOP2.TableLocal
import LTF.TOP2.LanguageLeast

/-!
# Restricting local tests and completing a single internal row

The larger rank need only supply its own local formulas. Doubling
the variable numbers leaves slot zero in place and frees slot one
for a guard. The smaller rank then obtains the same local tests
with all original external parameters.

In particular the range bound is proved for an assignment before it
is known to lie in the rank. One row of entries on that rank suffices
for the full table at the given width.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (InOmega Entry)
open LTF.B.Fm (setAt)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {W X n F l s : α}

private def restrictTo : B.Fm → B.Fm
  | .eq i j => .eq (i+i) (j+j)
  | .mem i j => .mem (i+i) (j+j)
  | .neg p => .neg (restrictTo p)
  | .imp p q => .imp (restrictTo p) (restrictTo q)
  | .all i p => .all (i+i) (.imp (.mem (i+i) 1) (restrictTo p))

private theorem boundedTruth (sub : SubsetOf r W X) (p : B.Fm) (σ θ : Nat → α)
    (side : σ 1 = W) (slots : ∀ i, σ (i+i) = θ i) :
    Local r X σ (restrictTo p) ↔ Local r W θ p := by
  induction p generalizing σ θ with
  | eq i j => simp only [restrictTo,Local,slots]
  | mem i j => simp only [restrictTo,Local,slots]
  | neg p ih => exact not_congr (ih σ θ side slots)
  | imp p q ih jh => exact imp_congr (ih σ θ side slots) (jh σ θ side slots)
  | all i p ih =>
    have atOne (x : α) : setAt σ (i+i) x 1 = W := by
      have ne : 1 ≠ i+i := by omega
      simp only [setAt,if_neg ne,side]
    have atSlot (x : α) (j : Nat) :
        setAt σ (i+i) x (j+j) = setAt θ i x j := by
      by_cases e : j = i
      · subst j
        simp only [setAt,if_pos rfl,ite_true]
      · have ne : j+j ≠ i+i := by omega
        simp only [setAt,if_neg ne,if_neg e,slots]
    have get (x : α) := ih _ _ (atOne x) (atSlot x)
    have gate (x : α) :
        Local r X (setAt σ (i+i) x) (.mem (i+i) 1) ↔ r x W := by
      change r (setAt σ (i+i) x (i+i)) (setAt σ (i+i) x 1) ↔ _
      rw [atOne]
      simp only [setAt,if_pos rfl,ite_true]
    change (∀ x : Point r X, Local r X (setAt σ (i+i) x.val) (.mem (i+i) 1) →
      Local r X (setAt σ (i+i) x.val) (restrictTo p)) ↔
        ∀ x : Point r W, Local r W (setAt θ i x.val) p
    constructor
    · intro h x
      let y : Point r X := ⟨x.val,sub _ x.property⟩
      exact (get x.val).mp (h y ((gate x.val).mpr x.property))
    · intro h x hx
      exact (get x.val).mpr (h ⟨x.val,(gate x.val).mp hx⟩)

/-- Only bound variables are restricted. No equivalence or replacement
of the external parameters is required. -/
theorem LocalRows.below (localRows : LocalRows r X) (d : Data r X)
    (sub : SubsetOf r W X) : LocalRows r W := by
  intro p θ
  let σ := fun j : Nat => if j = 1 then W else θ (j / 2)
  obtain ⟨A,row⟩ := d.trim (localRows (restrictTo p) σ) sub
  refine ⟨A,fun x => (row x).trans (and_congr Iff.rfl ?_)⟩
  apply boundedTruth sub p (setAt σ 0 x) (setAt θ 0 x) rfl
  intro i
  by_cases eq : i = 0
  · subst i
    rfl
  · have a : i+i ≠ 0 := by omega
    have b : i+i ≠ 1 := by omega
    have half : (i+i)/2 = i := by omega
    simp only [setAt,σ,if_neg eq,if_neg a,if_neg b,half]

namespace Data
variable (d : Data r W)
include d

private theorem boundedAtLocal (θ : Nat → α) (hw : θ 1 = W)
    (hi : r (θ 0) W) (maps : Maps r (θ 2) n W) :
    Local r W θ Assignments.rangeMatrix.body ↔ Assignments.Bounded r W (θ 2) (θ 0) := by
  simp only [Assignments.rangeMatrix,local_ex,local_conj,local_mem,local_univ,local_arr]
  have read (b k x : Point r W) := local_entry
    (θ := setAt (setAt (setAt θ 3 b.val) 4 k.val) 5 x.val) (m := 6)
    d 2 4 5 k.property x.property
  constructor
  · rintro ⟨b,_,inside⟩
    refine ⟨b.val,b.property,?_⟩
    intro k x hk e
    let i : Point r W := ⟨k,d.rank.closed _ hi k hk⟩
    let y : Point r W := ⟨x,maps.2 k x e⟩
    exact inside i y hk ((read b i y).mpr e)
  · rintro ⟨b,hb,bound⟩
    let B : Point r W := ⟨b,hb⟩
    refine ⟨B,?_,?_⟩
    · change r b (θ 1)
      exact hw.symm ▸ hb
    · exact fun k x hk e => bound k.val x.val hk ((read B k x).mp e)

theorem rangeOfLocal (localRows : LocalRows r W) (maps : Maps r s n W) :
    Rep r W (Assignments.Bounded r W s) := by
  let θ := fun i : Nat => if i = 1 then W else s
  apply (localRows Assignments.rangeMatrix.body θ).congr
  intro i hi
  exact d.boundedAtLocal (setAt θ 0 i) rfl hi maps

theorem assignmentOfLocal (localRows : LocalRows r W)
    (lim : G.Limit r l) (stage : Stage r l W) (hn : InOmega r n) (maps : Maps r s n W) :
    r s W := by
  obtain ⟨B,hb,small⟩ := Assignments.bounded d.rank hn maps (d.rangeOfLocal localRows maps)
  have bounded : Maps r s n B :=
    ⟨maps.1,fun k x e => small k x (Update.in_domain maps.1 e) e⟩
  exact assignmentsInStage lim stage (d.rank.natural hn) hb bounded

/-- The only row requested here is on W, with parameters n,W,F fixed.
No separation scheme for the Step formula is used. -/
theorem fullOfRow (localRows : LocalRows r W) (hn : InOmega r n)
    (lang : Language r n F) (low : ∀ s, Maps r s n W → r s W)
    (row : G.Row r (fun w => r w W ∧ G.Scan r (Table.Step r n W F) w)) :
    ∃ S, FullTable r n W F S := by
  obtain ⟨S,atS⟩ := row
  have sub : SubsetOf r F W := lang.2 W (d.rank.generated hn)
  have typed : TableDomain r n W F S := by
    intro w hw
    obtain ⟨p,t,h,pair⟩ := ((atS w).mp hw).2
    exact ⟨p,t,h.1,h.2.1,pair⟩
  have read (p t : α) : Entry r S p t ↔ Table.Step r n W F p t := by
    constructor
    · rintro ⟨w,hw,pair⟩
      obtain ⟨q,u,h,other⟩ := ((atS w).mp hw).2
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := w) (x := p) (y := t)
        (a := q) (b := u) pair other
      exact h
    · intro h
      obtain ⟨w,pair⟩ := d.rows.op p t
      have inside := d.rank.pair (sub p h.1) (low t h.2.1) pair
      exact ⟨w,(atS w).mpr ⟨inside,p,t,h,pair⟩,pair⟩
  have master : Table.Master r n W F S :=
    ⟨lang,read,d.overlapRowOf localRows hn low sub,
      fun D p => d.trim (d.either (d.mem D) (d.single p)) sub,
      fun p => d.trim (d.single p) sub⟩
  exact ⟨S,master.complete typed (d.doneRowOf localRows low sub master)⟩

end Data

#print axioms LocalRows.below
#print axioms Data.rangeOfLocal
#print axioms Data.assignmentOfLocal
#print axioms Data.fullOfRow
end LTF.TOP2.RangeCut
