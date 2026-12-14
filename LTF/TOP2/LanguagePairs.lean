import LTF.TOP2.LanguageCoordinates

/-!
# Equality of the coordinates of an ordered pair without a table

A Kuratowski pair with different coordinates cannot be properly
contained in another Kuratowski pair. With equal coordinates it is
contained in every pair having the same first coordinate. Taking the
downward closures of the two columns with second coordinate zero
and one therefore detects the diagonal. All tests below use only
the given rank, rows, extensionality and five stage tests.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Doubleton Pair Entry)
open LTF.H6.Rank (SubsetOf)
open LTF.H6.FiniteGraph (Maps)
variable {α : Type} {r : α → α → Prop} {W p q u v x y : α}

/-- A subpair either retains the right endpoint or collapses onto
the common left endpoint. -/
theorem pairBelow (hp : Pair r p x y) (hq : Pair r q u v) (sub : SubsetOf r p q) :
    x = u ∧ (y = x ∨ y = v) := by
  obtain ⟨a,b,s,t,h⟩ := hp
  obtain ⟨c,e,one,two,g⟩ := hq
  have ua : r u a := by
    rcases (g a).mp (sub a ((h a).mpr (.inl rfl))) with eq|eq
    · exact eq.symm ▸ (one u).mpr (.inl rfl)
    · exact eq.symm ▸ (two u).mpr (.inl rfl)
  have same : u = x := ((s u).mp ua).elim id id
  subst u
  refine ⟨rfl,?_⟩
  have yb := (t y).mpr (.inr rfl)
  rcases (g b).mp (sub b ((h b).mpr (.inr rfl))) with eq|eq
  · exact .inl (((one y).mp (eq ▸ yb)).elim id id)
  · exact (two y).mp (eq ▸ yb)

theorem collapsedBelow (extn : Update.SetExt r)
    (hp : Pair r p x x) (hq : Pair r q x v) : SubsetOf r p q := by
  obtain ⟨a,b,s,t,h⟩ := hp
  obtain ⟨c,e,one,_,g⟩ := hq
  have ac : a = c := extn (fun z => (s z).trans (one z).symm)
  have bc : b = c := extn (fun z => (t z).trans (one z).symm)
  intro z hz
  exact (g z).mpr (.inl (((h z).mp hz).elim (fun v => v.trans ac) (fun v => v.trans bc)))

namespace Data
variable (d : Data r W)
include d

theorem pairsIn :
    Rep r W (fun p => ∃ x y, Pair r p x y) := by
  apply (d.first W).congr
  intro p hp
  exact ⟨fun ⟨x,y,_,h⟩ => ⟨x,y,h⟩,fun ⟨x,y,h⟩ => ⟨x,y,(d.components hp h).1,h⟩⟩

theorem column (z : α) : Rep r W (fun p => ∃ x, Pair r p x z) := by
  obtain ⟨A,a⟩ := d.rows.two z z
  obtain ⟨B,b⟩ := d.rightTest A
  apply (d.both d.pairsIn (d.mem B)).congr
  intro p hp
  constructor
  · rintro ⟨⟨x,y,h⟩,pb⟩
    have same := ((a y).mp ((b p x y hp h).mp pb)).elim id id
    exact ⟨x,same ▸ h⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨x,z,h⟩,(b p x z hp h).mpr ((a z).mpr (.inl rfl))⟩

private theorem belowColumn (z : α) (hz : r z W) :
    Rep r W (fun p => ∃ x y, Pair r p x y ∧ (y = x ∨ y = z)) := by
  obtain ⟨D,row⟩ := d.column z
  apply (d.both d.pairsIn (d.down D)).congr
  intro p hp
  constructor
  · rintro ⟨⟨x,y,h⟩,q,_,hq,sub⟩
    obtain ⟨_,u,g⟩ := (row q).mp hq
    exact ⟨x,y,h,(pairBelow h g sub).2⟩
  · rintro ⟨x,y,h,e|e⟩
    · subst y
      obtain ⟨q,g⟩ := d.rows.op x z
      have qw := d.rank.pair (d.components hp h).1 hz g
      exact ⟨⟨x,x,h⟩,q,qw,(row q).mpr ⟨qw,x,g⟩,collapsedBelow d.extn h g⟩
    · subst y
      exact ⟨⟨x,z,h⟩,p,hp,(row p).mpr ⟨hp,x,h⟩,fun _ e => e⟩

theorem diagonalPairs : Rep r W (fun p => ∃ x, Pair r p x x) := by
  let K := d.kit
  have a := d.belowColumn (K.num 0) (d.rank.numeral (numeral K 0))
  have b := d.belowColumn (K.num 1) (d.rank.numeral (numeral K 1))
  apply (d.both a b).congr
  intro p _
  constructor
  · rintro ⟨⟨x,y,h,i⟩,u,v,g,j⟩
    obtain ⟨xu,yv⟩ := G.op_unique (r := r) (p := p) (x := x) (y := y)
      (a := u) (b := v) h g
    subst u
    subst v
    have same : y = x := by
      rcases i with e|e
      · exact e
      rcases j with f|f
      · exact f
      have impossible : (0 : Nat) = 1 := K.num_inj (e.symm.trans f)
      cases impossible
    subst y
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨x,x,h,.inl rfl⟩,x,x,h,.inl rfl⟩

theorem singletons : Rep r W (fun p => ∃ x, Doubleton r p x x) := by
  apply (d.union d.diagonalPairs).congr
  intro p hp
  constructor
  · rintro ⟨q,_,⟨x,a,b,one,two,both⟩,h⟩
    rcases (both p).mp h with e|e
    · exact ⟨x,e.symm ▸ one⟩
    · exact ⟨x,e.symm ▸ two⟩
  · rintro ⟨x,one⟩
    obtain ⟨q,both⟩ := d.rows.two p p
    exact ⟨q,d.rank.doubleton hp hp both,⟨x,p,p,one,one,both⟩,(both p).mpr (.inl rfl)⟩

theorem doubletons : Rep r W (fun p => ∃ x y, Doubleton r p x y) := by
  apply (d.union d.pairsIn).congr
  intro p hp
  constructor
  · rintro ⟨q,_,⟨x,y,a,b,one,two,both⟩,h⟩
    rcases (both p).mp h with e|e
    · exact ⟨x,x,e.symm ▸ one⟩
    · exact ⟨x,y,e.symm ▸ two⟩
  · rintro ⟨x,y,two⟩
    obtain ⟨a,one⟩ := d.rows.two x x
    obtain ⟨q,both⟩ := d.rows.two a p
    have xw := d.rank.closed p hp x ((two x).mpr (.inl rfl))
    have aw := d.rank.doubleton xw xw one
    exact ⟨q,d.rank.doubleton aw hp both,⟨x,y,a,p,one,two,both⟩,(both p).mpr (.inr rfl)⟩

/-- The identity graph is an actual internal assignment at every
width contained in W, including widths with no external numeral. -/
theorem identityGraph {n : α} (sub : SubsetOf r n W) :
    ∃ s, Maps r s n W ∧ ∀ i y, Entry r s i y ↔ r i n ∧ y = i := by
  obtain ⟨s,row⟩ := d.both d.diagonalPairs (d.first n)
  have read (i y : α) : Entry r s i y ↔ r i n ∧ y = i := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨_,⟨x,g⟩,u,v,un,j⟩ := (row p).mp hp
      have a := G.op_unique (r := r) (p := p) (x := i) (y := y) (a := x) (b := x) h g
      have b := G.op_unique (r := r) (p := p) (x := i) (y := y) (a := u) (b := v) h j
      exact ⟨b.1.symm ▸ un,a.2.trans a.1.symm⟩
    · rintro ⟨hi,eq⟩
      subst y
      obtain ⟨p,h⟩ := d.rows.op i i
      have iw := sub i hi
      exact ⟨p,(row p).mpr ⟨d.rank.pair iw iw h,⟨i,h⟩,i,i,hi,h⟩,h⟩
  refine ⟨s,⟨⟨?_,?_⟩,?_⟩,read⟩
  · intro p hp
    exact ((row p).mp hp).2.2
  · exact fun i hi => ⟨i,(read i i).mpr ⟨hi,rfl⟩,fun y hy => ((read i y).mp hy).2.symm⟩
  · intro i y h
    obtain ⟨hi,eq⟩ := (read i y).mp h
    subst y
    exact sub i hi


omit d in
private theorem hitsTwo {s a b i j : α} (small : Doubleton r s a b)
    (hi : r i s) (hj : r j s) (ne : i ≠ j) :
    Doubleton r s i j := by
  rcases (small i).mp hi with e|e
  · subst i
    rcases (small j).mp hj with f|f
    · exact (ne f.symm).elim
    · subst j
      exact small
  · subst i
    rcases (small j).mp hj with f|f
    · subst j
      exact fun z => (small z).trans ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩
    · exact (ne f.symm).elim

omit d in
private theorem binaryGraph (K : G.Numerals.Kit r) (v : Env r W) :
    Doubleton r (code K v 2) (K.pair (K.num 0) (v 0).val)
      (K.pair (K.num 1) (v 1).val) :=
  K.double_ok _ _

/-- At width two the two required cells exhaust a doubleton. -/
theorem binaryMaps (K : G.Numerals.Kit r) :
    Rep r W (fun s => Maps r s (K.num 2) W) := by
  apply (d.both d.doubletons (d.filled K 2)).congr
  intro s hs
  constructor
  · rintro ⟨⟨a,b,small⟩,full⟩
    obtain ⟨x,p,ps,hp⟩ := full 0 (by decide)
    obtain ⟨y,q,qs,hq⟩ := full 1 (by decide)
    have ne : p ≠ q := by
      intro e
      subst q
      have same := G.op_unique (r := r) (p := p) (x := K.num 0) (y := x)
        (a := K.num 1) (b := y) hp hq
      exact Nat.zero_ne_one (K.num_inj same.1)
    have row := hitsTwo small ps qs ne
    have xw := (d.components (d.rank.closed s hs p ps) hp).2
    have yw := (d.components (d.rank.closed s hs q qs) hq).2
    let v : Env r W := fun i => if i = 0 then ⟨x,xw⟩ else ⟨y,yw⟩
    have u : p = K.pair (K.num 0) (v 0).val :=
      Update.pair_unique d.extn hp (K.pair_ok _ _)
    have w : q = K.pair (K.num 1) (v 1).val :=
      Update.pair_unique d.extn hq (K.pair_ok _ _)
    have eq : s = code K v 2 := by
      apply d.extn
      intro z
      rw [row z,binaryGraph K v z,u,w]
    exact eq.symm ▸ codeMaps K v 2
  · intro maps
    obtain ⟨v,rfl⟩ := d.canonical K maps
    exact ⟨⟨_,_,binaryGraph K v⟩,codeFilled K v 2⟩

end Data
#print axioms pairBelow
#print axioms Data.diagonalPairs
#print axioms Data.singletons
#print axioms Data.doubletons
#print axioms Data.identityGraph
#print axioms Data.binaryMaps
end LTF.TOP2.RangeCut
