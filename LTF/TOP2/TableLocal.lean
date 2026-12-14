import LTF.TOP2.TableMaster
import LTF.TOP2.LanguageLocalTerms
import LTF.TOP2.LanguageRange

/-!
# Local comparison and local detection on a limit rank

The syntax bound F is a subset of W. The domains and truth objects
of two partial calculations need not belong to W. All assignments into
W of the given internal width do belong to W, so comparison over that
level checks every assignment.

The domain detector binds the two syntax codes p → p and ¬(p → p)
inside W. Its only table argument is the actual separated Step row.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (mapsTo binary tag)
open LTF.B.Fm (setAt)
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {n W F D E S T t : α}

/-- Slots 0,1,2 are the formula code, width and carrier.
The two domain/table pairs occupy 3 through 6. -/
private def testAt : Scoped 8 :=
  arr (mapsTo 7 1 2) (equivF (entry 4 0 7) (entry 6 0 7))

private def testOverlap : Scoped 7 :=
  arr (mem 0 3) (arr (mem 0 5) (univ testAt))

/-- Slots 0,1,2 are the formula code, table and assignment. -/
private def testAtCodes : Scoped 5 :=
  conj (binary 3 3 0 0) (conj (tag 2 4 3) (neg (entry 1 4 2)))

private def testDomain : Scoped 3 := existsF (existsF testAtCodes)

namespace Data
variable (d : Data r W)
include d

private theorem agreesAt (θ : Nat → α) (hp : r (θ 0) W)
    (hn : r (θ 1) W) (hw : θ 2 = W) (hs : r (θ 7) W) :
    Local r W θ testAt.body ↔
      (Maps r (θ 7) (θ 1) W → (Entry r (θ 4) (θ 0) (θ 7) ↔ Entry r (θ 6) (θ 0) (θ 7))) := by
  rw [testAt,local_arr,local_equiv,local_maps (θ := θ) (m := 8) d 7 1 2 hs hn hw,
    local_entry (θ := θ) (m := 8) d 4 0 7 hp hs,
    local_entry (θ := θ) (m := 8) d 6 0 7 hp hs]
  exact Iff.rfl

private theorem agrees (θ : Nat → α) (hp : r (θ 0) W)
    (hn : r (θ 1) W) (hw : θ 2 = W) (low : ∀ s, Maps r s (θ 1) W → r s W) :
    Local r W θ testOverlap.body ↔
      Table.Overlap r (θ 1) W (θ 3) (θ 4) (θ 5) (θ 6) (θ 0) := by
  rw [testOverlap,local_arr,local_mem,local_arr,local_mem,local_univ]
  have read (s : Point r W) := d.agreesAt (setAt θ 7 s.val) hp hn hw s.property
  constructor
  · intro h a b s hs
    let x : Point r W := ⟨s,low s hs⟩
    exact (read x).mp (h a b x) hs
  · exact fun h a b s => (read s).mpr (h a b s.val)

private theorem codesAt (θ : Nat → α) (hp : r (θ 0) W) (hs : r (θ 2) W)
    (hb : r (θ 3) W) (hz : r (θ 4) W) :
    Local r W θ testAtCodes.body ↔
      Node r 3 (θ 3) (θ 0) (θ 0) ∧ Tagged r 2 (θ 4) (θ 3) ∧
      ¬ Entry r (θ 1) (θ 4) (θ 2) := by
  rw [testAtCodes,local_conj,local_conj,local_neg,
    local_node (θ := θ) (m := 5) d 3 3 0 0 hb hp hp,
    local_tag (θ := θ) (m := 5) d 2 4 3 hz hb,
    local_entry (θ := θ) (m := 5) d 1 4 2 hz hs]
  exact Iff.rfl

private theorem markers (p : α) (hp : r p W) :
    ∃ b z : Point r W, Node r 3 b.val p p ∧ Tagged r 2 z.val b.val := by
  let K := d.kit
  have zero : B.IsNum r 0 (K.num 0) := K.empty
  have one : B.IsNum r 1 (K.num 1) := ⟨K.num 0,zero,K.mem_put _ _⟩
  have two : B.IsNum r 2 (K.num 2) := ⟨K.num 1,one,K.mem_put _ _⟩
  have three : B.IsNum r 3 (K.num 3) := ⟨K.num 2,two,K.mem_put _ _⟩
  obtain ⟨a,double⟩ := d.rows.op p p
  obtain ⟨b,imp⟩ := d.rows.op (K.num 3) a
  have node : Node r 3 b p p := ⟨a,double,K.num 3,three,imp⟩
  have low := d.rank.node hp hp node
  obtain ⟨z,negation⟩ := d.rows.op (K.num 2) b
  have tagged : Tagged r 2 z b := ⟨K.num 2,two,negation⟩
  exact ⟨⟨b,low⟩,⟨z,d.rank.tagged low tagged⟩,node,tagged⟩

private theorem detected (θ : Nat → α) (h : Table.Master r n W F (θ 1))
    (hp : r (θ 0) F) (pw : r (θ 0) W) (hs : Maps r (θ 2) n W) (sw : r (θ 2) W) :
    Local r W θ testDomain.body ↔ Table.Done r n W F (θ 0) := by
  rw [testDomain,local_ex]
  have atCodes (b z : Point r W) :=
    d.codesAt (setAt (setAt θ 3 b.val) 4 z.val) pw sw b.property z.property
  constructor
  · rintro ⟨b,test⟩
    obtain ⟨z,ok⟩ := (local_ex testAtCodes).mp test
    obtain ⟨node,tagged,entryTest⟩ := (atCodes b z).mp ok
    exact (h.detects hp node tagged hs).mpr entryTest
  · intro done
    obtain ⟨b,z,node,tagged⟩ := d.markers (θ 0) pw
    exact ⟨b,(local_ex testAtCodes).mpr ⟨z,(atCodes b z).mpr
      ⟨node,tagged,(h.detects hp node tagged hs).mp done⟩⟩⟩

theorem overlapRowOf (localRows : LocalRows r W)
    (hn : InOmega r n) (low : ∀ s, Maps r s n W → r s W)
    (sub : SubsetOf r F W) (D S E T : α) :
    G.Row r (fun p => r p F ∧ Table.Overlap r n W D S E T p) := by
  let θ := fun i : Nat => if i = 1 then n else if i = 2 then W else if i = 3 then D
    else if i = 4 then S else if i = 5 then E else T
  refine d.trim ?_ sub
  apply (localRows testOverlap.body θ).congr
  intro p hp
  exact d.agrees (setAt θ 0 p) hp (d.rank.natural hn) rfl low

theorem doneRowOf (localRows : LocalRows r W)
    (low : ∀ s, Maps r s n W → r s W) (sub : SubsetOf r F W)
    (h : Table.Master r n W F S) (s : α) (hs : Maps r s n W) :
    G.Row r (fun p => r p F ∧ Table.Done r n W F p) := by
  let θ := fun i : Nat => if i = 1 then S else s
  obtain ⟨A,row⟩ := d.trim (localRows testDomain.body θ) sub
  refine ⟨A,fun p => (row p).trans ?_⟩
  have see (hp : r p F) := d.detected (setAt θ 0 p) h hp (sub p hp) hs (low s hs)
  exact ⟨fun v => ⟨v.1,(see v.1).mp v.2⟩,fun v => ⟨v.1,(see v.1).mpr v.2⟩⟩

variable (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
include step

theorem overlapRow (hn : InOmega r n) (low : ∀ s, Maps r s n W → r s W)
    (sub : SubsetOf r F W) (D S E T : α) :
    G.Row r (fun p => r p F ∧ Table.Overlap r n W D S E T p) :=
  d.overlapRowOf (d.localRow step) hn low sub D S E T

theorem doneRow (low : ∀ s, Maps r s n W → r s W) (sub : SubsetOf r F W)
    (h : Table.Master r n W F S) (s : α) (hs : Maps r s n W) :
    G.Row r (fun p => r p F ∧ Table.Done r n W F p) :=
  d.doneRowOf (d.localRow step) low sub h s hs

end Data

/-- Comparison for the restriction of an image table to F and the
actual table on F, as well as for arbitrary partial domains. -/
theorem compatible (lim : G.Limit r t) (stage : Stage r t W) (hn : InOmega r n)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r)
    (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
    (lang : Language r n F) (src : Table.Partial r n W F D S) (tgt : Table.Partial r n W F E T) :
    ∀ p, r p F → Table.Overlap r n W D S E T p := by
  have d : Data r W := ⟨rankBound lim stage,rows,extn,cuts⟩
  have sub : SubsetOf r F W := lang.2 W (d.rank.generated hn)
  have low (s) (hs : Maps r s n W) := inLimit lim stage hn hs rows extn cuts step
  exact Table.Partial.compatible lang src tgt (d.overlapRow step hn low sub D S E T)

theorem fullTable (lim : G.Limit r t) (stage : Stage r t W) (hn : InOmega r n)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r)
    (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
    (lang : Language r n F) : ∃ S, FullTable r n W F S := by
  have d : Data r W := ⟨rankBound lim stage,rows,extn,cuts⟩
  have sub : SubsetOf r F W := lang.2 W (d.rank.generated hn)
  have low (s) (hs : Maps r s n W) := inLimit lim stage hn hs rows extn cuts step
  have pairs : Table.Box r n W F W :=
    fun p s hp hs => box lim stage hn rows extn cuts step p s (sub p hp) hs
  obtain ⟨S,typed,read⟩ := StepCuts.select step pairs
  have h : Table.Master r n W F S :=
    ⟨lang,read,d.overlapRow step hn low sub,
      fun D p => d.trim (d.either (d.mem D) (d.single p)) sub,
      fun p => d.trim (d.single p) sub⟩
  exact ⟨S,h.complete typed (d.doneRow step low sub h)⟩

#print axioms Data.overlapRowOf
#print axioms Data.doneRowOf
#print axioms Data.overlapRow
#print axioms Data.doneRow
#print axioms compatible
#print axioms fullTable
end LTF.TOP2.RangeCut
