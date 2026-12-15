import LTF.TOP2.TableLow
import LTF.TOP2.Quotient

/-!
# Recover insertion from the overlap matrix

The empty graph is an assignment of empty width. A single pair bound
contains an entry for that assignment at every member of the set being
cut. Comparing this bound with the empty graph turns the overlap test
into the complement of an intersection, relative to the set being cut.
Three such cuts recover the full insertion matrix.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry)
open LTF.B.Fm (setAt)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {z F S D E p : α}

/-- A representative of any one object excludes a falling closed cover.
An empty raw row then gives an empty object in the same quotient. -/
theorem emptyOfLevel (L : G.Level r) (X : L.World) : ∃ Z, G.EmptyAt L.mem Z := by
  apply L.emptySet
  obtain ⟨x,hx,_⟩ := L.rep X
  obtain ⟨t,xt,tr⟩ := L.cover x
  apply Classical.byContradiction
  intro no
  apply hx
  refine ⟨t,xt,?_⟩
  intro v hv
  apply Classical.byContradiction
  intro miss
  exact no ⟨v,fun u uv => miss ⟨u,tr v hv u uv,uv⟩⟩

def sixMatrices : List B.Fm :=
  [languageMatrix.body, Assignments.rangeMatrix.body,
    CutSyntax.compiled.overlap.code.body, CutSyntax.compiled.doneAt.code.body,
    CutSyntax.compiled.entries.code.body, CutSyntax.compiled.extend.code.body]

theorem sixMatrices_length : sixMatrices.length = 6 := rfl

def SixSeparation (r : α → α → Prop) :=
  ∀ p ∈ sixMatrices, B.Valid r (B.ZAx.sep p).form

namespace SixSeparation

theorem overlap (sep : SixSeparation r) :
    B.Valid r (B.ZAx.sep CutSyntax.compiled.overlap.code.body).form :=
  sep CutSyntax.compiled.overlap.code.body (.tail _ (.tail _ (.head _)))

private theorem noEntry (empty : G.EmptyAt r z) {x y : α} : ¬ Entry r z x y := by
  rintro ⟨w,hw,_⟩
  exact empty w hw

private theorem emptyMap (empty : G.EmptyAt r z) : Maps r z z z :=
  ⟨⟨fun w hw => (empty w hw).elim,fun i hi => (empty i hi).elim⟩,
    fun _ _ e => (noEntry empty e).elim⟩

theorem overlapAt (empty : G.EmptyAt r z) (entry : Entry r S p z) :
    Table.Overlap r z z D S E z p ↔ ¬ (r p D ∧ r p E) := by
  constructor
  · rintro h ⟨hd,he⟩
    exact noEntry empty ((h hd he z (emptyMap empty)).mp entry)
  · exact fun h hd he => (h ⟨hd,he⟩).elim

private theorem relativeCut (q : CutSyntax.Five)
    (valid : B.Valid r (B.ZAx.sep q.overlap.code.body).form)
    (empty : G.EmptyAt r z) (entries : ∀ x, r x F → Entry r S x z) (D E : α) :
    G.Row r (fun x => r x F ∧ ¬ (r x D ∧ r x E)) := by
  let θ := fun i : Nat => match i with
    | 3 => D
    | 4 => S
    | 5 => E
    | _ => z
  have cut : G.Row r (fun x => r x F ∧ Table.Overlap r z z D S E z x) :=
    q.overlap.slice valid θ F
  obtain ⟨K,row⟩ := cut
  refine ⟨K,fun x => (row x).trans ?_⟩
  constructor
  · exact fun h => ⟨h.1,(overlapAt empty (entries x h.1)).mp h.2⟩
  · exact fun h => ⟨h.1,(overlapAt empty (entries x h.1)).mpr h.2⟩

/-- The bound F is arbitrary. Neither the old row D nor the element p
has to be included in it. -/
theorem insertRow (q : CutSyntax.Five)
    (valid : B.Valid r (B.ZAx.sep q.overlap.code.body).form)
    (rows : G.Rows r) (empty : G.EmptyAt r z) (F D p : α) :
    G.Row r (fun x => r x F ∧ (r x D ∨ x = p)) := by
  obtain ⟨C,hf,hz,tr⟩ := rows.common F z
  obtain ⟨S,box⟩ := rows.box C
  have entries (x : α) (hx : r x F) : Entry r S x z := box x z (tr F hf x hx) hz
  obtain ⟨P,single⟩ := rows.two p p
  obtain ⟨A,ha⟩ := relativeCut q valid empty entries D D
  obtain ⟨B,hb⟩ := relativeCut q valid empty entries P P
  obtain ⟨K,hk⟩ := relativeCut q valid empty entries A B
  refine ⟨K,fun x => (hk x).trans ?_⟩
  constructor
  · rintro ⟨xf,neg⟩
    refine ⟨xf,?_⟩
    apply Classical.byContradiction
    intro no
    have xd : ¬ r x D := fun h => no (.inl h)
    have xp : ¬ r x P := fun h => no (.inr (((single x).mp h).elim id id))
    exact neg ⟨(ha x).mpr ⟨xf,fun t => xd t.1⟩,(hb x).mpr ⟨xf,fun t => xp t.1⟩⟩
  · rintro ⟨xf,hit⟩
    refine ⟨xf,?_⟩
    rintro ⟨xa,xb⟩
    rcases hit with d|e
    · exact ((ha x).mp xa).2 ⟨d,d⟩
    · have h := (single x).mpr (.inl e)
      exact ((hb x).mp xb).2 ⟨h,h⟩

theorem insertValid (q : CutSyntax.Five)
    (valid : B.Valid r (B.ZAx.sep q.overlap.code.body).form)
    (rows : G.Rows r) (empty : G.EmptyAt r z) :
    B.Valid r (B.ZAx.sep q.insert.code.body).form := by
  apply Quotient.rawValidOfSlices q.insert.code.body
  intro θ F
  obtain ⟨K,row⟩ := insertRow q valid rows empty F (θ 1) (θ 2)
  exact ⟨K,fun x => (row x).trans
    (and_congr Iff.rfl (q.insert.eval α r (setAt θ 0 x)).symm)⟩

private theorem restore (a b c d e f g : B.Fm) (P : B.Fm → Prop)
    (six : ∀ p ∈ [a,b,c,d,e,g], P p) (extra : P f) :
    ∀ p ∈ [a,b,c,d,e,f,g], P p := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six _ (.head _)
  · exact six _ (.tail _ (.head _))
  · exact six _ (.tail _ (.tail _ (.head _)))
  · exact six _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact six _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact extra
  · exact six _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- The recovered seventh instance feeds the existing table construction
with its original global insertion field. -/
theorem withRows (sep : SixSeparation r) (rows : G.Rows r) {z : α}
    (empty : G.EmptyAt r z) : TableSeparation r :=
  restore languageMatrix.body Assignments.rangeMatrix.body
    CutSyntax.compiled.overlap.code.body CutSyntax.compiled.doneAt.code.body
    CutSyntax.compiled.entries.code.body CutSyntax.compiled.insert.code.body
    CutSyntax.compiled.extend.code.body (fun p => B.Valid r (B.ZAx.sep p).form)
    sep (insertValid CutSyntax.compiled sep.overlap rows empty)

end SixSeparation

#print axioms emptyOfLevel
#print axioms SixSeparation.overlapAt
#print axioms SixSeparation.insertRow
#print axioms SixSeparation.withRows
end LTF.TOP2
