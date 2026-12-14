import LTF.TOP2.LanguagePairs

/-!
# Converse of a relation on the rank

For different endpoints an ordered pair contains a unique doubleton
that is not a singleton. Its presence in the union of a relation
detects either orientation. The same test on the complement separates
the two directions. Equal endpoints are handled by the initial relation
itself. The input may be an external graph.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Doubleton Pair Entry)
variable {α : Type} {r : α → α → Prop} {W p x y a b : α}
  {P : α → Prop} {R : α → α → Prop}

theorem scanAt (h : Pair r p x y) : G.Scan r R p ↔ R x y := by
  constructor
  · rintro ⟨i,j,hij,q⟩
    obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := p) (x := x) (y := y)
      (a := i) (b := j) h q
    exact hij
  · exact fun hit => ⟨x,y,hit,h⟩

private theorem orientations (u : Doubleton r p x y) (v : Doubleton r p a b)
    (two : ¬ ∃ z, Doubleton r p z z) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have ne : x ≠ y := by
    rintro rfl
    exact two ⟨x,u⟩
  have i := (v x).mp ((u x).mpr (.inl rfl))
  have j := (v y).mp ((u y).mpr (.inr rfl))
  rcases i with e|e
  · exact .inl ⟨e,j.resolve_left (fun g => ne (e.trans g.symm))⟩
  · exact .inr ⟨e,j.resolve_right (fun g => ne (e.trans g.symm))⟩

namespace Data
variable (d : Data r W)
include d

theorem hits (h : Rep r W P) : Rep r W (fun p => ∃ z, r z p ∧ P z) := by
  obtain ⟨A,row⟩ := d.compl h
  apply (d.compl (d.sub A)).congr
  intro p hp
  constructor
  · intro no
    apply Classical.byContradiction
    intro miss
    exact no (fun z hz => (row z).mpr ⟨d.rank.closed p hp z hz,fun hit => miss ⟨z,hz,hit⟩⟩)
  · exact fun ⟨z,hz,t⟩ small => ((row z).mp (small z hz)).2 t

theorem scanOf (h : Rep r W P)
    (atPair : ∀ p x y, r p W → Pair r p x y → (P p ↔ R x y)) :
    Rep r W (G.Scan r R) := by
  apply (d.both d.pairsIn h).congr
  intro p hp
  constructor
  · rintro ⟨⟨x,y,g⟩,test⟩
    exact ⟨x,y,(atPair p x y hp g).mp test,g⟩
  · rintro ⟨x,y,test,g⟩
    exact ⟨⟨x,y,g⟩,(atPair p x y hp g).mpr test⟩

theorem scanGraph (D : α) : Rep r W (G.Scan r (Entry r D)) := by
  apply d.scanOf (d.mem D)
  intro p x y _ h
  constructor
  · exact fun hit => ⟨p,hit,h⟩
  · rintro ⟨q,hq,g⟩
    exact Update.pair_unique d.extn g h ▸ hq

theorem scanNot (h : Rep r W (G.Scan r R)) : Rep r W (G.Scan r (fun x y => ¬ R x y)) :=
  d.scanOf (d.compl h) (fun _ _ _ _ g => not_congr (scanAt g))

omit d in
private theorem shared (g : Pair r p x y) (z : α) (hz : r z p)
    (two : ¬ ∃ w, Doubleton r z w w) : Doubleton r z x y := by
  obtain ⟨s,t,one,both,pair⟩ := g
  rcases (pair z).mp hz with e|e
  · exact (two ⟨x,e.symm ▸ one⟩).elim
  · exact e.symm ▸ both

theorem symmetrize (h : Rep r W (G.Scan r R)) :
    Rep r W (G.Scan r (fun x y => R x y ∨ R y x)) := by
  have across := d.hits (d.both (d.union h) (d.compl d.singletons))
  apply d.scanOf (d.either h across)
  intro p x y hp g
  constructor
  · rintro (direct|⟨z,zp,⟨q,_,⟨a,b,t,k⟩,zq⟩,two⟩)
    · exact .inl ((scanAt g).mp direct)
    have u := shared g z zp two
    have v := shared (r := r) (p := q) (x := a) (y := b) k z zq two
    rcases orientations u v two with ⟨l,m⟩|⟨l,m⟩
    · subst a
      subst b
      exact .inl t
    · subst a
      subst b
      exact .inr t
  · rintro (direct|rev)
    · exact .inl ((scanAt g).mpr direct)
    by_cases e : x = y
    · subst y
      exact .inl ((scanAt g).mpr rev)
    obtain ⟨xw,yw⟩ := d.components hp g
    obtain ⟨s,z,_,both,pair⟩ := g
    obtain ⟨u,one⟩ := d.rows.two y y
    obtain ⟨q,outer⟩ := d.rows.two u z
    have k : Pair r q y x := ⟨u,z,one,fun w => (both w).trans ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩,outer⟩
    refine .inr ⟨z,(pair z).mpr (.inr rfl),
      ⟨q,d.rank.pair yw xw k,⟨y,x,rev,k⟩,(outer z).mpr (.inr rfl)⟩,?_⟩
    rintro ⟨w,only⟩
    have a := ((only x).mp ((both x).mpr (.inl rfl))).elim id id
    have b := ((only y).mp ((both y).mpr (.inr rfl))).elim id id
    exact e (a.trans b.symm)

theorem flip (h : Rep r W (G.Scan r R)) :
    Rep r W (G.Scan r (fun x y => R y x)) := by
  have yes := d.symmetrize h
  have no := d.symmetrize (d.scanNot h)
  apply d.scanOf (d.either (d.both yes (d.compl h)) (d.compl no))
  intro p x y _ g
  change ((G.Scan r (fun a b => R a b ∨ R b a) p ∧ ¬ G.Scan r R p) ∨
    ¬ G.Scan r (fun a b => ¬ R a b ∨ ¬ R b a) p) ↔ R y x
  rw [scanAt g,scanAt g,scanAt g]
  constructor
  · rintro (⟨t,miss⟩|bad)
    · exact t.resolve_left miss
    · exact Classical.byContradiction (fun miss => bad (.inr miss))
  · intro t
    by_cases v : R x y
    · exact .inr (fun no => no.elim (fun a => a v) (fun b => b t))
    · exact .inl ⟨.inr t,v⟩

theorem transpose (D : α) :
    ∃ E, ∀ x y, Entry r E x y ↔ r x W ∧ r y W ∧ Entry r D y x := by
  obtain ⟨E,row⟩ := d.flip (d.scanGraph D)
  refine ⟨E,fun x y => ?_⟩
  constructor
  · rintro ⟨p,he,h⟩
    obtain ⟨hp,test⟩ := (row p).mp he
    obtain ⟨xw,yw⟩ := d.components hp h
    exact ⟨xw,yw,(scanAt h).mp test⟩
  · rintro ⟨xw,yw,read⟩
    obtain ⟨p,h⟩ := d.rows.op x y
    exact ⟨p,(row p).mpr ⟨d.rank.pair xw yw h,⟨x,y,read,h⟩⟩,h⟩

end Data
#print axioms Data.hits
#print axioms Data.scanOf
#print axioms Data.symmetrize
#print axioms Data.flip
#print axioms Data.transpose
end LTF.TOP2.RangeCut
