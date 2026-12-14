import LTF.TOP2.TableAnswer

/-!
# The actual image of every assignment

Read a positive equality at the chosen width. To determine the
second coordinate of a pair even when h x = i, repeat x in a
constant assignment at the internal successor width. At least one
of i and n differs from h x. The transferred equality at those
indices identifies the value at i. The concrete pair itself is
unchanged when it is used in different source assignments.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.B.Fm (Holds setAt)
open LTF.H6.Atomic (Node)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {h : α → α}
    {n m V W i j x w l t s : α}

private theorem naturalNext (hn : InOmega r n) (step : B.IsSucc r n m) : InOmega r m := by
  let f := fun (D z : α) => setAt (setAt (fun _ => m) 3 D) 4 z
  change ∀ D : α,
    (∀ z : α, Holds r (f D z) (B.emptyAt 4) → r z D) →
    (∀ z : α, r z D → ∀ v : α, Holds r (setAt (f D z) 5 v) (B.succAt 4 5) → r v D) →
    r m D
  intro D base inductiveStep
  have zero (z : α) (hz : B.IsNum r 0 z) : r z D :=
    base z ((B.holds_emptyAt (r := r) (s := f D z) 4).mpr hz)
  have grow (z : α) (hz : r z D) (v : α) (e : B.IsSucc r z v) : r v D :=
    inductiveStep z hz v ((B.holds_succAt (r := r) (s := setAt (f D z) 5 v) 4 5).mpr e)
  exact grow n (naturalMember hn zero grow) m step

private theorem constantMap (d : Data r W) (inside : r V W) (hm : InOmega r m)
    (hx : r x V) : ∃ c, Maps r c m V ∧ ∀ k, r k m → Entry r c k x := by
  obtain ⟨c,typed,total⟩ := d.constantRow x m (d.rank.closed V inside x hx)
    (d.rank.closed _ (d.rank.natural hm))
  have value (k y : α) (e : Entry r c k y) : x = y := by
    obtain ⟨z,hz,pair⟩ := e
    obtain ⟨u,_,other⟩ := typed z hz
    exact (G.op_unique (r := r) (p := z) (x := u) (y := x)
      (a := k) (b := y) other pair).2
  refine ⟨c,⟨⟨?_,fun k hk => ⟨x,total k hk,value k⟩⟩,?_⟩,total⟩
  · intro z hz
    obtain ⟨u,hu,pair⟩ := typed z hz
    exact ⟨u,x,hu,pair⟩
  · exact fun k y e => value k y e ▸ hx

namespace StageRows
variable (rows : StageRows r)
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (move : Motion r V W h)
include rows left src right tgt inside move

/-- The formula used here is the genuine equality atom i = j.
No transported assignment or entry law is assumed. -/
theorem equalAt (hn : InOmega r n) (maps : Maps r s n V)
    (hi : r i n) (hj : r j n) (a : Entry r s i x) (b : Entry r s j x) :
    r s W ∧ Maps r (h s) n W ∧
      ∃ y z, Entry r (h s) i y ∧ Entry r (h s) j z ∧ y = z := by
  obtain ⟨F,S,T,⟨lang,source,target⟩,image⟩ :=
    rows.choose left src right tgt inside move hn
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  have fw := lang.inStage ((rankBound left src).generated hn) d.rank inside
  have sw := TableDomain.inStage source.1 right tgt (d.rank.natural hn) inside fw
  let K := d.kit
  let q := K.pair (K.num 0) (K.pair i j)
  have eq : Node r 0 q i j :=
    ⟨K.pair i j,K.pair_ok i j,K.num 0,numeral K 0,K.pair_ok _ _⟩
  have yes := ((source.2 _ maps).1 i j q ⟨hi,hj,eq⟩).mpr ⟨x,x,a,b,rfl⟩
  obtain ⟨low,valid,answer⟩ := move.answer d inside hn fw sw lang source target image maps yes
  exact ⟨low,valid,((target.2 _ valid).1 i j q ⟨hi,hj,eq⟩).mp answer⟩

/-- This determines h w on pairs w with any natural index below n
and any value in V, including the case where h x equals the index. -/
theorem movePair (hn : InOmega r n) (hi : r i n)
    (hx : r x V) (pair : Pair r w i x) : Pair r (h w) i (h x) := by
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  let K := d.kit
  let m := K.put n n
  have hm : InOmega r m := naturalNext hn (K.mem_put n n)
  have im : r i m := (K.mem_put n n i).mpr (.inl hi)
  have fresh : ∃ j, r j m ∧ h x ≠ j := by
    by_cases e : h x = i
    · refine ⟨n,(K.mem_put n n n).mpr (.inr rfl),?_⟩
      intro same
      have eq := e.symm.trans same
      rw [eq] at hi
      exact asymmOfMinimal rows.rows rows.minimal n n hi hi
    · exact ⟨i,im,e⟩
  obtain ⟨j,jm,ne⟩ := fresh
  obtain ⟨c,maps,read⟩ := constantMap d inside hm hx
  obtain ⟨low,valid,equal⟩ :=
    rows.equalAt left src right tgt inside move hm maps im jm (read _ im) (read _ jm)
  obtain ⟨u,hu,first⟩ := read _ im
  have hw : r w c := Update.pair_unique rows.extn first pair ▸ hu
  exact move.pairFromEquality d.rank hm im jm ne low hw pair (read _ jm) valid equal

/-- Even the empty graph moves to itself. For nonempty width,
the same h s works simultaneously at every index. -/
theorem assignmentImage (hn : InOmega r n) (maps : Maps r s n V) :
    Maps r (h s) n W ∧ ∀ i x, Entry r s i x → Entry r (h s) i (h x) := by
  have upper := rankBound right tgt
  by_cases nonempty : ∃ i, r i n
  · obtain ⟨i,hi⟩ := nonempty
    obtain ⟨x,hit,_⟩ := maps.1.2 i hi
    obtain ⟨low,valid,_⟩ := rows.equalAt left src right tgt inside move hn maps hi hi hit hit
    refine ⟨valid,?_⟩
    intro k y e
    have hk := Update.in_domain maps.1 e
    have hy := maps.2 _ _ e
    obtain ⟨u,hu,pair⟩ := e
    exact ⟨h u,move.member _ _ (upper.closed s low u hu) low hu,
      rows.movePair left src right tgt inside move hn hk hy pair⟩
  · have none (k y : α) (e : Entry r s k y) := nonempty ⟨k,Update.in_domain maps.1 e⟩
    have empty : B.IsNum r 0 s := by
      intro u hu
      obtain ⟨k,_,hk,_⟩ := maps.1.1 u hu
      exact nonempty ⟨k,hk⟩
    obtain ⟨U,base,fixed⟩ := move.fixed
    rw [fixed s (base.empty s empty)]
    exact ⟨⟨maps.1,fun k y e => (none k y e).elim⟩,fun k y e => (none k y e).elim⟩

end StageRows

#print axioms StageRows.equalAt
#print axioms StageRows.movePair
#print axioms StageRows.assignmentImage
end LTF.TOP2.RangeCut
