import LTF.TOP2.TableShallow
import LTF.TOP2.LanguagePalette

/-!
# Membership from two families of omitted markers

In the first family s omits the marker for y. In the second it
omits the markers for both z and y. Extend s by the set Q of all
second-family markers. A chain u ∈ a ∈ Q would exclude every
ordinary point u except z and y. If u ∈ v is an edge between
ordinary points, then a first-family marker above v would also
give a forbidden chain. This forces v = y, and then u = z.

An edge between ordinary points can itself be detected by the
same height test, by trying to add the entire ordinary domain V.
The two sorts of extension are both represented by downward
closure, without forming a graph of choices of extensions.
-/
namespace LTF.TOP2.RangeCut
open LTF.G.Numerals (Kit)
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V P Q s t z y : α}

def Link (r : α → α → Prop) (V t : α) :=
  ∃ u v, r u t ∧ r v t ∧ r u V ∧ r v V ∧ r u v

private theorem addTop (K : Kit r) (asymm : ∀ x y, r x y → ¬ r y x)
    (cl : G.Closed r V) (short : Shallow r t)
    (off : ∀ a, r a t → ¬ r V a) (no : ¬ Link r V t) :
    Shallow r (K.put t V) := by
  have absent (a : α) (h : r a (K.put t V)) : ¬ r V a := by
    rcases (K.mem_put t V a).mp h with g|e
    · exact off a g
    · subst a
      exact fun a => asymm V V a a
  intro a b c ha hb hc ab bc
  have ta := ((K.mem_put t V a).mp ha).elim id (fun e => (absent b hb (e ▸ ab)).elim)
  have tb := ((K.mem_put t V b).mp hb).elim id (fun e => (absent c hc (e ▸ bc)).elim)
  rcases (K.mem_put t V c).mp hc with hit|eq
  · exact short a b c ta tb hit ab bc
  · subst c
    exact no ⟨a,b,ta,tb,cl b bc a ab,bc,ab⟩

private theorem noTop (edge : Link r V t) {u : α}
    (short : Shallow r u) (has : r V u) (sub : SubsetOf r t u) : False := by
  obtain ⟨a,b,ha,hb,_,bv,ab⟩ := edge
  exact short a b V (sub a ha) (sub b hb) has ab bv

namespace Data
variable (d : Data r W)
include d

theorem contains (a : α) : Rep r W (fun t => r a t) := by
  apply (d.meets (d.single a)).congr
  intro t _
  exact ⟨fun ⟨b,h,e⟩ => e ▸ h,fun h => ⟨a,h,rfl⟩⟩

theorem linkRow (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x)
    (hw : r V W) (cl : G.Closed r V) :
    Rep r W (fun t => Shallow r t ∧ (∀ a, r a t → ¬ r V a) ∧ Link r V t) := by
  have short := d.shallowRow prev asymm
  obtain ⟨D,row⟩ := d.both short (d.contains V)
  have away := d.compl (d.meets (d.contains V))
  apply (d.both short (d.both away (d.compl (d.down D)))).congr
  intro t ht
  constructor
  · rintro ⟨h,out,miss⟩
    have off (a : α) (ha : r a t) : ¬ r V a := fun e => out ⟨a,ha,e⟩
    refine ⟨h,off,Classical.byContradiction ?_⟩
    intro no
    let K := d.kit
    have inside := d.adjoint K ht hw
    exact miss ⟨_,inside,(row _).mpr
      ⟨inside,addTop K asymm cl h off no,(K.mem_put t V V).mpr (.inr rfl)⟩,
      fun a e => (K.mem_put t V a).mpr (.inl e)⟩
  · rintro ⟨h,off,edge⟩
    refine ⟨h,fun ⟨a,ha,e⟩ => off a ha e,?_⟩
    rintro ⟨u,_,hit,sub⟩
    obtain ⟨_,small,has⟩ := (row u).mp hit
    exact noTop edge small has sub

end Data

namespace CellFrame
variable (f : CellFrame r W V P Q) (asymm : ∀ x y, r x y → ¬ r y x)
    (hz : r z V) (hy : r y V)
    (tags : ∀ a, r a s → r a P ∨ r a Q)
    (left : ∀ u, r u V → ((∃ a, r a s ∧ r a P ∧ r u a) ↔ u ≠ y))
    (right : ∀ u, r u V → ((∃ a, r a s ∧ r a Q ∧ r u a) ↔ u ≠ z ∧ u ≠ y))

include asymm left right in
private theorem extract (sub : SubsetOf r s t) (has : r Q t)
    (small : Shallow r t) (edge : Link r V t) : r z y := by
  obtain ⟨a,b,ha,hb,av,bv,ab⟩ := edge
  have eq : b = y := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,_,bp⟩ := (left b bv).mpr ne
    exact small a b p ha hb (sub p hp) ab bp
  subst b
  have ay : a ≠ y := fun e => asymm y y (e ▸ ab) (e ▸ ab)
  have az : a = z := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨q,hq,qq,aq⟩ := (right a av).mpr ⟨ne,ay⟩
    exact small a q Q ha (sub q hq) has aq qq
  exact az ▸ ab

include f asymm hz hy tags left right in
private theorem extend (edge : r z y) {t : α}
    (row : ∀ a, r a t ↔ ((r a s ∨ a = z) ∨ a = y) ∨ a = Q) :
    Shallow r t ∧ (∀ a, r a t → ¬ r V a) := by
  have point (a : α) (av : r a V) (b : α) (bs : r b s) : ¬ r b a :=
    fun e => (f.off b (tags b bs)).1 (f.closed a av b e)
  have no (a : α) (av : r a V) : ¬ r a Q :=
    fun hit => (f.off a (.inr hit)).1 av
  have notQ (a : α) (av : r a V) : ¬ r Q a :=
    fun h => f.qout (f.closed a av Q h)
  have irrefl (a : α) (e : r a a) := asymm a a e e
  have bottom (a : α) (ha : r a t) : ¬ r a z := by
    rcases (row a).mp ha with ((g|g)|g)|g
    · exact point z hz a g
    · subst a
      exact irrefl z
    · subst a
      exact asymm z y edge
    · subst a
      exact notQ z hz
  have top (a : α) (ha : r a t) : ¬ r y a := by
    rcases (row a).mp ha with ((g|g)|g)|g
    · rcases tags a g with p|q
      · exact fun e => (left y hy).mp ⟨a,g,p,e⟩ rfl
      · exact fun e => ((right y hy).mp ⟨a,g,q,e⟩).2 rfl
    · subst a
      exact asymm z y edge
    · subst a
      exact irrefl y
    · subst a
      exact no y hy
  constructor
  · intro a b c ha hb hc ab bc
    rcases (row b).mp hb with ((bs|e)|e)|e
    · rcases tags b bs with p|q
      · rcases (row c).mp hc with ((cs|e)|e)|e
        · exact f.free b c (.inl p) (tags c cs) bc
        · subst c
          exact point z hz b bs bc
        · subst c
          exact point y hy b bs bc
        · subst c
          exact f.sep b p bc
      · rcases (row a).mp ha with ((g|g)|g)|g
        · exact f.free a b (tags a g) (.inr q) ab
        · subst a
          exact ((right z hz).mp ⟨b,bs,q,ab⟩).1 rfl
        · subst a
          exact ((right y hy).mp ⟨b,bs,q,ab⟩).2 rfl
        · subst a
          exact f.clean b (.inr q) ab
    · subst b
      exact bottom a ha ab
    · subst b
      exact top c hc bc
    · subst b
      rcases (row c).mp hc with ((cs|e)|e)|e
      · exact f.clean c (tags c cs) bc
      · subst c
        exact notQ z hz bc
      · subst c
        exact notQ y hy bc
      · subst c
        exact irrefl Q bc
  · intro a ha
    rcases (row a).mp ha with ((g|g)|g)|g
    · exact (f.off a (tags a g)).2
    · subst a
      exact asymm z V hz
    · subst a
      exact asymm y V hy
    · subst a
      exact f.vout

end CellFrame

namespace Data
variable (d : Data r W)
include d

theorem atom (prev : Previous r) (asymm : ∀ x y, r x y → ¬ r y x)
    {V P Q : α} (f : CellFrame r W V P Q) :
    ∃ D, ∀ s z y, r s W → r z V → r y V →
      (∀ a, r a s → r a P ∨ r a Q) →
      (∀ u, r u V → ((∃ a, r a s ∧ r a P ∧ r u a) ↔ u ≠ y)) →
      (∀ u, r u V → ((∃ a, r a s ∧ r a Q ∧ r u a) ↔ u ≠ z ∧ u ≠ y)) →
      (r s D ↔ r z y) := by
  obtain ⟨A,row⟩ := d.both (d.contains Q) (d.linkRow prev asymm f.hw f.closed)
  obtain ⟨D,readAt⟩ := d.down A
  refine ⟨D,?_⟩
  intro s z y hs hz hy tags left right
  constructor
  · intro e
    obtain ⟨_,t,_,h,sub⟩ := (readAt s).mp e
    obtain ⟨_,has,small,_,link⟩ := (row t).mp h
    exact CellFrame.extract asymm left right sub has small link
  · intro e
    let K := d.kit
    let t := K.put (K.put (K.put s z) y) Q
    have get (a : α) : r a t ↔ ((r a s ∨ a = z) ∨ a = y) ∨ a = Q := by
      unfold t
      rw [K.mem_put,K.mem_put,K.mem_put]
    have hw : r t W := d.adjoint K
      (d.adjoint K (d.adjoint K hs (d.rank.closed _ f.hw z hz))
        (d.rank.closed _ f.hw y hy)) f.qw
    obtain ⟨short,off⟩ := f.extend asymm hz hy tags left right e get
    have link : Link r V t := ⟨z,y,(get z).mpr (.inl (.inl (.inr rfl))),
      (get y).mpr (.inl (.inr rfl)),hz,hy,e⟩
    exact (readAt s).mpr ⟨hs,t,hw,(row t).mpr
      ⟨hw,(get Q).mpr (.inr rfl),short,off,link⟩,
      fun a h => (get a).mpr (.inl (.inl (.inl h)))⟩

end Data

theorem Palette.frame (c : Palette r W V) (hv : r V W) (closed : G.Closed r V)
    (vx : ∃ x, r x V) {i j : Nat} (ne : i ≠ j) :
    CellFrame r W V (c.color i) (c.color j) := by
  have readAt (a : α) (h : r a (c.color i) ∨ r a (c.color j)) :
      ∃ n x, a = c.tag n x := by
    rcases h with h|h
    · exact ⟨i,(c.labels i a).mp h⟩
    · exact ⟨j,(c.labels j a).mp h⟩
  obtain ⟨x,hx⟩ := vx
  let a : Point r V := ⟨x,hx⟩
  have label := (c.labels j (c.tag j a)).mpr ⟨a,rfl⟩
  refine ⟨hv,closed,c.inside j,?_,?_,?_,?_,?_,?_⟩
  · intro b h
    obtain ⟨k,t,rfl⟩ := readAt b h
    exact ⟨c.outside k t,c.noTop k t⟩
  · intro b e hb he
    obtain ⟨k,t,rfl⟩ := readAt b hb
    obtain ⟨l,u,rfl⟩ := readAt e he
    exact c.free k l t u
  · intro b hb he
    obtain ⟨t,e⟩ := (c.labels i b).mp hb
    obtain ⟨u,f⟩ := (c.labels j b).mp he
    exact ne (c.inject i j t u (e.symm.trans f)).1
  · exact fun h => c.outside j a (closed (c.color j) h (c.tag j a) label)
  · intro b h
    obtain ⟨k,t,rfl⟩ := readAt b h
    exact c.off k t (c.color j) (fun u hu => ⟨j,(c.labels j u).mp hu⟩) ⟨_,label⟩
  · intro h
    obtain ⟨u,e⟩ := (c.labels j V).mp h
    exact c.distinct j u e

#print axioms Data.linkRow
#print axioms Data.atom
#print axioms Palette.frame
end LTF.TOP2.RangeCut
