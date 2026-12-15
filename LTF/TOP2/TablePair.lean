import LTF.TOP2.InterfaceMotion

/-!
# Recovering the coordinates of pairs from positive membership

In an image pair, the fixed singleton of the first coordinate
determines the first coordinate exactly. The second coordinate is
determined whenever its image differs from the first.

If those two images coincide, use a graph containing a second pair
for the same source value at a different index. Equality of the two
target values then determines the missing coordinate. This concerns
the image of the original ordered pair itself.
-/
namespace LTF.TOP2.RangeCut.Motion
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (single)
variable {α : Type} {r : α → α → Prop} {h : α → α}
  {V W i j x y w m c : α} (move : Motion r V W h) (upper : RankBound r W)
include move upper

theorem coordinates (low : ∀ U, RankBound r U → r i U)
    (hw : r w W) (pre : Pair r w i x) (post : Pair r (h w) j y) :
    j = i ∧ (h x ≠ i → y = h x) := by
  obtain ⟨U,base,fixed⟩ := move.fixed
  obtain ⟨a,b,one,two,pair⟩ := pre
  obtain ⟨u,v,first,second,image⟩ := post
  have aw := (pair a).mpr (.inl rfl)
  have bw := (pair b).mpr (.inr rfl)
  have aW := upper.closed w hw a aw
  have bW := upper.closed w hw b bw
  have ha := move.member a w aW hw aw
  rw [fixed a (base.doubleton (low U base) (low U base) one)] at ha
  have ji : j = i := by
    have ja : r j a := by
      rcases (image a).mp ha with e|e
      · exact e.symm ▸ (first j).mpr (.inl rfl)
      · exact e.symm ▸ (second j).mpr (.inl rfl)
    exact ((one j).mp ja).elim id id
  refine ⟨ji,?_⟩
  intro ne
  have xb := (two x).mpr (.inr rfl)
  have hit := move.member x b (upper.closed b bW x xb) bW xb
  have side : h x = j ∨ h x = y := by
    rcases (image _).mp (move.member b w bW hw bw) with e|e
    · exact .inl (((first (h x)).mp (e ▸ hit)).elim id id)
    · exact (second (h x)).mp (e ▸ hit)
  exact side.elim (fun e => (ne (e.trans ji)).elim) Eq.symm

/-- The same concrete pair w can be used in any other graph.
The proof needs only the equality at i,j in this auxiliary graph. -/
theorem pairFromEquality (hm : InOmega r m) (hi : r i m) (hj : r j m)
    (ne : h x ≠ j) (hc : r c W) (hw : r w c) (pair : Pair r w i x)
    (other : Entry r c j x) (maps : Maps r (h c) m W)
    (equal : ∃ a b, Entry r (h c) i a ∧ Entry r (h c) j b ∧ a = b) :
    Pair r (h w) i (h x) := by
  have low (k : α) (hk : r k m) (U : α) (base : RankBound r U) : r k U :=
    base.closed _ (base.natural hm) k hk
  have hit {z : α} (hz : r z c) : r (h z) (h c) :=
    move.member z c (upper.closed c hc z hz) hc hz
  obtain ⟨v,hv,q⟩ := other
  obtain ⟨k,b,_,image⟩ := maps.1.1 (h v) (hit hv)
  obtain ⟨index,value⟩ := move.coordinates upper (low j hj)
    (upper.closed c hc v hv) q image
  have second : Entry r (h c) j (h x) := by
    have e := value ne
    exact ⟨h v,hit hv,index ▸ e ▸ image⟩
  obtain ⟨u,t,first,atJ,eq⟩ := equal
  have ux := eq.trans (single maps.1 j t (h x) atJ second)
  obtain ⟨l,a,_,out⟩ := maps.1.1 (h w) (hit hw)
  have pos := (move.coordinates upper (low i hi) (upper.closed c hc w hw) pair out).1
  have tmp : Pair r (h w) i a := pos ▸ out
  have ax := (single maps.1 i a u ⟨h w,hit hw,tmp⟩ first).trans ux
  exact ax ▸ tmp

#print axioms coordinates
#print axioms pairFromEquality
end LTF.TOP2.RangeCut.Motion
