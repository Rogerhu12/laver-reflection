import LTF.TOP2.TagFounded

/-!
# Certified old labels and their restricted rows

A certificate is a PA bitset. Every listed label is old. Each is
either numeric, a labelled doubleton whose two children are listed,
or an unlabelled row with three distinct listed members. Verification
uses only the arithmetic edge at the current trial and the bitset.

At a composite parent, the last six cell entries can be changed
while preserving the incoming edge, provided the new cell is old.
This permits a label for each trace on the certified subdomain.
-/
namespace LTF.TOP2.TagAdmit
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first positive positive_spec positive_unique)
open LTF.G.UnitPA.Coded (path data)
open LTF.TOP2.Intersections (code combine)
open LTF.TOP2.TagLevel (reader Level named)

variable {M : Type} [Ops M]

def tail (x y : M) : M :=
  pair (num 3) (pair x (pair y (A.Model.pack (fun _ : Fin 3 => num 0))))

def Shape (z x y : M) := ∃ m b r, z = code m (tail x y) b r

/-- A syntactic doubleton test, including the numeric initial segments. -/
def Dbl (z x y : M) :=
  (∃ u v w, z = pair (num 0) u ∧ x = pair (num 0) v ∧ y = pair (num 0) w ∧
    ∀ t, lt t u ↔ t = v ∨ t = w) ∨ Shape z x y ∨ Shape z y x

variable (f P : Form 10) (ρ : Fin 8 → M)

def edge := GuardCut.edge f (combine f reader (Probes.test f reader P)) ρ

def Rule (A : M → Prop) (z : M) :=
  (∃ v, z = pair (num 0) v) ∨
  (∃ x y, Shape z x y ∧ A x ∧ A y ∧
    ∀ u, TagCut.prior f reader ρ u → (edge f P ρ u z ↔ u = x ∨ u = y)) ∨
  ((¬ ∃ x y, Shape z x y) ∧ ∃ x y w, A x ∧ A y ∧ A w ∧
    x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ edge f P ρ x z ∧ edge f P ρ y z ∧ edge f P ρ w z)

def Good (s : M) :=
  ∀ z, bit s z → TagCut.prior f reader ρ z ∧ Rule f P ρ (bit s) z

def Admit (z : M) := ∃ s, Good f P ρ s ∧ bit s z

abbrev Point := TagTest.Tag (Admit f P ρ)

def relation : Point f P ρ → Point f P ρ → Prop :=
  TagTest.rel (Admit f P ρ) (edge f P ρ)

theorem prior {z : M} (hz : Admit f P ρ z) : TagCut.prior f reader ρ z := by
  obtain ⟨s,g,h⟩ := hz
  exact (g z h).1

def toOld (x : Point f P ρ) : TagLevel.Point f ρ := ⟨x.val,prior f P ρ x.property⟩

private theorem liftRule {A B : M → Prop} {z : M}
    (h : ∀ x, A x → B x) (r : Rule f P ρ A z) : Rule f P ρ B z := by
  rcases r with n | ⟨x,y,q,u,v,row⟩ | ⟨off,x,y,w,u,v,t,rest⟩
  · exact .inl n
  · exact .inr (.inl ⟨x,y,q,h x u,h y v,row⟩)
  · exact .inr (.inr ⟨off,x,y,w,h x u,h y v,h w t,rest⟩)

theorem casesOf {z : M} (hz : Admit f P ρ z) : Rule f P ρ (Admit f P ρ) z := by
  obtain ⟨s,good,h⟩ := hz
  exact liftRule f P ρ (fun _ t => ⟨s,good,t⟩) (good z h).2

variable [IsPA M]

private theorem together {s t : M} (hs : Good f P ρ s) (ht : Good f P ρ t) :
    ∃ u, Good f P ρ u ∧ ∀ x, bit u x ↔ bit s x ∨ bit t x := by
  obtain ⟨u,spec⟩ := Inst.bit_union s t
  refine ⟨u,?_,spec⟩
  intro x h
  rcases (spec x).mp h with a|b
  · exact ⟨(hs x a).1,liftRule f P ρ (fun y e => (spec y).mpr (.inl e)) (hs x a).2⟩
  · exact ⟨(ht x b).1,liftRule f P ρ (fun y e => (spec y).mpr (.inr e)) (ht x b).2⟩

private theorem put {s z : M} (g : Good f P ρ s) (old : TagCut.prior f reader ρ z)
    (r : Rule f P ρ (bit s) z) : Admit f P ρ z := by
  obtain ⟨t,spec⟩ := Inst.bit_insert s z
  refine ⟨t,?_,(spec z).mpr (.inr rfl)⟩
  have incl (y : M) (h : bit s y) := (spec y).mpr (.inl h)
  intro x h
  rcases (spec x).mp h with a|rfl
  · exact ⟨(g x a).1,liftRule f P ρ incl (g x a).2⟩
  · exact ⟨old,liftRule f P ρ incl r⟩

/-- A finite collection of children can be certified together. -/
theorem certify {z : M} (old : TagCut.prior f reader ρ z)
    (r : Rule f P ρ (Admit f P ρ) z) : Admit f P ρ z := by
  rcases r with n | ⟨x,y,q,⟨s,g,i⟩,⟨t,h,j⟩,row⟩ |
      ⟨off,x,y,w,⟨s,g,i⟩,⟨t,h,j⟩,⟨u,l,k⟩,rest⟩
  · have empty : Good f P ρ (num 0) := fun v hv => (not_lt_zero v (Inst.bit_lt hv)).elim
    exact put f P ρ empty old (.inl n)
  · obtain ⟨_,good,eq⟩ := together f P ρ g h
    exact put f P ρ good old (.inr (.inl ⟨x,y,q,(eq x).mpr (.inl i),(eq y).mpr (.inr j),row⟩))
  · obtain ⟨_,left,a⟩ := together f P ρ g h
    obtain ⟨_,good,b⟩ := together f P ρ left l
    exact put f P ρ good old (.inr (.inr ⟨off,x,y,w,
      (b x).mpr (.inl ((a x).mpr (.inl i))),(b y).mpr (.inl ((a y).mpr (.inr j))),
      (b w).mpr (.inr k),rest⟩))

variable (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
  (pos : lt (num 0) p)

include hp in
theorem number (v : M) : Admit f P ρ (pair (num 0) v) :=
  certify f P ρ (TagMarker.number f reader ρ p hp v) (.inl ⟨v,rfl⟩)

include hp pos in
theorem read (k x : M) :
    edge f P ρ x (named p k) ↔ TagCut.prior f reader ρ x ∧ Level (TagCut.prior f reader ρ) k x :=
  (Intersections.original f reader (Probes.test f reader P) ρ x (named p k)
    (TagLevel.old f ρ p hp pos k) (TagLevel.off p k)).trans (TagLevel.read f ρ p hp k x)

include hp pos in
theorem levelName (k : M) : Admit f P ρ (named p k) := by
  have digit (v : M) : edge f P ρ (pair (num 0) v) (named p k) :=
    (read f P ρ p hp pos k _).mpr
      ⟨TagMarker.number f reader ρ p hp v,TagLevel.number _ _ _⟩
  have ne {i j : Nat} (h : i ≠ j) : pair (num 0 : M) (num i) ≠ pair (num 0) (num j) :=
    fun eq => h (num_inj.mp (pair_inj eq).2)
  refine certify f P ρ (TagLevel.old f ρ p hp pos k) (.inr (.inr ⟨?_,_,_,_,
    number f P ρ p hp (num 0),number f P ρ p hp (num 1),number f P ρ p hp (num 2),
    ne (by decide),ne (by decide),ne (by decide),digit _,digit _,digit _⟩))
  rintro ⟨x,y,m,b,r,e⟩
  exact TagLevel.off p k m (tail x y) b r e

private theorem atRange (m t b r x : M) :
    sat (ext x (ext (code m t b r) ρ)) (data f reader).range ↔
      sat (ext x (ext m ρ)) (data f reader).below := by
  let z := code m t b r
  have top : sat (ext m (ext z ρ)) positive :=
    (positive_spec ρ m z).mpr ⟨t,pair (num 1) (pair b r),rfl⟩
  rw [(data f reader).range_spec]
  constructor
  · rintro ⟨v,mark,h⟩
    obtain rfl := positive_unique ρ m v z top mark
    exact h
  · exact fun h => ⟨m,top,h⟩

/-- Changing only the unused tail at a composite destination preserves
its incoming edge on every input, even outside the old domain. -/
theorem rehead (m t u b r : M)
    (left : TagCut.prior f reader ρ (code m t b r))
    (right : TagCut.prior f reader ρ (code m u b r))
    (keep : Intersections.anchored f reader ρ b) (x : M) :
    edge f P ρ x (code m t b r) ↔ edge f P ρ x (code m u b r) := by
  let T := Probes.test f reader P
  let o := combine f reader T
  refine (GuardCut.old f o T ρ x (code m t b r) left).symm.trans ?_
  refine (Intersections.composite f reader T ρ x m t b r left keep).trans ?_
  refine Iff.trans ?_ (GuardCut.old f o T ρ x (code m u b r) right)
  refine Iff.trans ?_ (Intersections.composite f reader T ρ x m u b r right keep).symm
  exact and_congr ((atRange f ρ m t b r x).trans (atRange f ρ m u b r x).symm) Iff.rfl

include hp pos in
private theorem boundedCopy (k : M) (a : TagLevel.Point f ρ) :
    ∃ m b r,
      let z := code m (TagFresh.tail (num 0 : M)) b r
      TagCut.prior f reader ρ z ∧ bit b (named p k) ∧
      ∀ x, TagCut.prior f reader ρ x →
        (edge f P ρ x z ↔ Level (TagCut.prior f reader ρ) k x ∧ edge f P ρ x a.val) := by
  let T := Probes.test f reader P
  let o := combine f reader T
  have ha := TagLevel.old f ρ p hp pos k
  obtain ⟨m,b,r,hz,hit,row⟩ := Intersections.below f reader T ρ p hp pos
    (named p k) a.val ha (TagLevel.off p k)
  let z := code m (TagFresh.tail (num 0 : M)) b r
  refine ⟨m,b,r,hz,hit,fun x hx => ?_⟩
  refine (GuardCut.old f o T ρ x z hz).symm.trans ((row x).trans (and_congr ?_ ?_))
  · refine (GuardCut.old f o T ρ x (named p k) ha).trans ?_
    exact (read f P ρ p hp pos k x).trans ⟨And.right,fun h => ⟨hx,h⟩⟩
  · exact GuardCut.old f o T ρ x a.val a.property

include tr hp pos in
/-- Doubletons keep both names in the tail and retain the same
one-level bound as the original unrestricted construction. -/
theorem double (k : M) (x y : Point f P ρ)
    (hx : Level (TagCut.prior f reader ρ) k x.val)
    (hy : Level (TagCut.prior f reader ρ) k y.val) :
    ∃ z : Point f P ρ, Level (TagCut.prior f reader ρ) (S k) z.val ∧
      G.Double (relation f P ρ) x y z := by
  obtain ⟨a,_,row⟩ := TagLevel.double f P ρ tr p hp pos k (toOld f P ρ x) (toOld f P ρ y) hx hy
  obtain ⟨m,b,r,h0,hit,copy⟩ := boundedCopy f P ρ p hp pos k a
  let t := tail x.val y.val
  let z := code m t b r
  let c : Fin 7 → M := ext m (ext (num 3) (ext x.val (ext y.val (fun _ => num 0))))
  have old : TagCut.prior f reader ρ z :=
    (TagFresh.oldAt f reader ρ p hp c (pair (num 1) (pair b r))).mpr pos
  have ha := TagLevel.old f ρ p hp pos k
  have valid : Intersections.anchored f reader ρ b := ⟨named p k,hit,ha⟩
  have actual (u : M) (hu : TagCut.prior f reader ρ u) :
      edge f P ρ u z ↔ u = x.val ∨ u = y.val := by
    refine (rehead f P ρ m t (TagFresh.tail (num 0)) b r old h0 valid u).trans ?_
    refine (copy u hu).trans ?_
    refine (and_congr Iff.rfl (row ⟨u,hu⟩)).trans ?_
    constructor
    · rintro ⟨_,e | e⟩
      · exact .inl (congrArg Subtype.val e)
      · exact .inr (congrArg Subtype.val e)
    · rintro (rfl|rfl)
      · exact ⟨hx,.inl rfl⟩
      · exact ⟨hy,.inr rfl⟩
  have cert := certify f P ρ old (.inr (.inl ⟨x.val,y.val,⟨m,b,r,rfl⟩,
    x.property,y.property,actual⟩))
  refine ⟨⟨z,cert⟩,.inr ⟨m,t,b,r,named p k,rfl,hit,ha,TagLevel.native p k⟩,fun u => ?_⟩
  refine (actual u.val (prior f P ρ u.property)).trans ?_
  exact or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩

private theorem unmarked (m b r : M) :
    ¬ ∃ x y, Shape (code m (TagFresh.tail (num 0)) b r) x y := by
  rintro ⟨x,y,i,j,k,e⟩
  have h : (num 0 : M) = num 3 := (pair_inj (pair_inj (pair_inj e).1).2).1
  exact (by decide : (0 : Nat) ≠ 3) (num_inj.mp h)

include tr hp pos in
private theorem many (a : TagLevel.Point f ρ) (x y w : Point f P ρ)
    (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w)
    (ex : edge f P ρ x.val a.val) (ey : edge f P ρ y.val a.val) (ew : edge f P ρ w.val a.val) :
    ∃ z : Point f P ρ, ∀ u : Point f P ρ, relation f P ρ u z ↔ edge f P ρ u.val a.val := by
  obtain ⟨m,b,r,old,_,copy⟩ := boundedCopy f P ρ p hp pos a.val a
  let z := code m (TagFresh.tail (num 0)) b r
  have same (u : Point f P ρ) : edge f P ρ u.val z ↔ edge f P ρ u.val a.val := by
    refine (copy u.val (prior f P ρ u.property)).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    exact TagLevel.down f (Probes.test f reader P) ρ tr a.property (TagLevel.atSelf _ _) e
  have cert := certify f P ρ old (.inr (.inr ⟨unmarked m b r,x.val,y.val,w.val,
    x.property,y.property,w.property,fun h => xy (Subtype.ext h),fun h => xw (Subtype.ext h),
    fun h => yw (Subtype.ext h),(same x).mpr ex,(same y).mpr ey,(same w).mpr ew⟩))
  exact ⟨⟨z,cert⟩,same⟩

include tr hp pos in
/-- Every original row has a certified representative on the
restricted domain. Split according to the actual restricted trace. -/
theorem trace (a : TagLevel.Point f ρ) :
    ∃ z : Point f P ρ, ∀ x : Point f P ρ, relation f P ρ x z ↔ edge f P ρ x.val a.val := by
  let D := fun x : Point f P ρ => edge f P ρ x.val a.val
  by_cases live : ∃ x, D x
  · obtain ⟨x,hx⟩ := live
    have small (y : Point f P ρ) (hy : D y) (pairRow : ∀ w, D w → w = x ∨ w = y) :
        ∃ z : Point f P ρ, ∀ u : Point f P ρ, relation f P ρ u z ↔ D u := by
      have low (w : Point f P ρ) (h : D w) :=
        TagLevel.down f (Probes.test f reader P) ρ tr (x := w.val) a.property
          (TagLevel.atSelf _ a.val) h
      obtain ⟨z,_,row⟩ := double f P ρ tr p hp pos a.val x y (low x hx) (low y hy)
      refine ⟨z,fun u => (row u).trans ⟨?_,pairRow u⟩⟩
      rintro (rfl|rfl)
      · exact hx
      · exact hy
    by_cases other : ∃ y, D y ∧ x ≠ y
    · obtain ⟨y,hy,xy⟩ := other
      by_cases third : ∃ w, D w ∧ x ≠ w ∧ y ≠ w
      · obtain ⟨w,hw,xw,yw⟩ := third
        exact many f P ρ tr p hp pos a x y w xy xw yw hx hy hw
      apply small y hy
      intro w hw
      by_cases e : w = x
      · exact .inl e
      exact .inr (Classical.byContradiction (fun g => third ⟨w,hw,Ne.symm e,Ne.symm g⟩))
    apply small x hx
    intro w hw
    exact .inl (Classical.byContradiction (fun e => other ⟨w,hw,Ne.symm e⟩))
  · refine ⟨⟨_,number f P ρ p hp (num 0)⟩,fun u => ⟨?_,fun e => (live ⟨u,e⟩).elim⟩⟩
    intro e
    obtain ⟨i,_,h⟩ := (TagLevel.underNumber f (combine f reader (Probes.test f reader P))
      ρ u.val (num 0)).mp e
    exact (not_lt_zero i h).elim

theorem shapeUnique {z a b x y : M} (s : Shape z a b) (t : Shape z x y) :
    a = x ∧ b = y := by
  obtain ⟨i,j,k,e⟩ := s
  obtain ⟨m,r,u,h⟩ := t
  have eq : tail a b = tail x y := (pair_inj (pair_inj (e.symm.trans h)).1).2
  have rest := (pair_inj (pair_inj eq).2)
  exact ⟨rest.1,(pair_inj rest.2).1⟩

theorem shaped {z x y : M} (hz : Admit f P ρ z) (h : Shape z x y) :
    Admit f P ρ x ∧ Admit f P ρ y ∧
      ∀ u, TagCut.prior f reader ρ u → (edge f P ρ u z ↔ u = x ∨ u = y) := by
  rcases casesOf f P ρ hz with ⟨v,e⟩ | ⟨a,b,s,ha,hb,row⟩ | ⟨off,_⟩
  · obtain ⟨m,j,k,tag⟩ := h
    have tall := pair_pos m (tail x y)
    rw [← (pair_inj (e.symm.trans tag)).1] at tall
    exact (lt_irrefl _ tall).elim
  · obtain ⟨rfl,rfl⟩ := shapeUnique s h
    exact ⟨ha,hb,row⟩
  · exact (off ⟨x,y,h⟩).elim

include hp in
theorem children {z x y : M} (hz : Admit f P ρ z) (h : Dbl z x y) :
    Admit f P ρ x ∧ Admit f P ρ y := by
  rcases h with ⟨u,v,w,_,rfl,rfl,_⟩ | s | s
  · exact ⟨number f P ρ p hp v,number f P ρ p hp w⟩
  · exact ⟨(shaped f P ρ hz s).1,(shaped f P ρ hz s).2.1⟩
  · exact ⟨(shaped f P ρ hz s).2.1,(shaped f P ρ hz s).1⟩

private theorem orderOf {a b x y : M} (ax : a = x ∨ a = y) (bx : b = x ∨ b = y)
    (xa : x = a ∨ x = b) (ya : y = a ∨ y = b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rcases ax with rfl|rfl
  · rcases bx with h|h
    · exact .inl ⟨rfl,ya.elim (fun e => h.trans e.symm) Eq.symm⟩
    · exact .inl ⟨rfl,h⟩
  · rcases bx with h|h
    · exact .inr ⟨rfl,h⟩
    · exact .inr ⟨rfl,xa.elim (fun e => h.trans e.symm) Eq.symm⟩

private theorem noThird {a b c x y : M} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) : False := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  all_goals first | exact ab (ha.trans hb.symm) | exact ac (ha.trans hc.symm) | exact bc (hb.trans hc.symm)

private theorem viewed {v : M} (w : M) :
    edge f P ρ (pair (num 0) w) (pair (num 0) v) ↔ lt w v := by
  refine (TagLevel.underNumber f (combine f reader (Probes.test f reader P)) ρ _ _).trans ?_
  constructor
  · rintro ⟨i,e,h⟩
    exact ((pair_inj e).2).symm ▸ h
  · exact fun h => ⟨w,rfl,h⟩

include hp in
/-- The arithmetic syntax recognizes exactly the doubleton rows on
the restricted carrier. Both arguments may be the same label. -/
theorem double_iff (z x y : Point f P ρ) :
    Dbl z.val x.val y.val ↔ G.Double (relation f P ρ) x y z := by
  let o := combine f reader (Probes.test f reader P)
  have digits (u : Point f P ρ) (v : M) (e : z.val = pair (num 0) v) :
      relation f P ρ u z ↔ ∃ i, u.val = pair (num 0) i ∧ lt i v := by
    change edge f P ρ u.val z.val ↔ _
    rw [e]
    exact TagLevel.underNumber f o ρ u.val v
  have asValues (w : Point f P ρ) :
      (w = x ∨ w = y) ↔ (w.val = x.val ∨ w.val = y.val) :=
    or_congr ⟨congrArg Subtype.val,Subtype.ext⟩ ⟨congrArg Subtype.val,Subtype.ext⟩
  constructor
  · intro h w
    refine Iff.trans ?_ (asValues w).symm
    rcases h with ⟨u,v,i,e,ex,ey,order⟩ | s | s
    · refine (digits w u e).trans ?_
      rw [ex,ey]
      constructor
      · rintro ⟨j,hj,small⟩
        rcases (order j).mp small with rfl|rfl
        · exact .inl hj
        · exact .inr hj
      · rintro (h|h)
        · exact ⟨v,h,(order v).mpr (.inl rfl)⟩
        · exact ⟨i,h,(order i).mpr (.inr rfl)⟩
    · exact (shaped f P ρ z.property s).2.2 w.val (prior f P ρ w.property)
    · exact ((shaped f P ρ z.property s).2.2 w.val (prior f P ρ w.property)).trans or_comm
  · intro row
    have hit (w : Point f P ρ) :
        edge f P ρ w.val z.val ↔ w.val = x.val ∨ w.val = y.val :=
      (row w).trans (asValues w)
    rcases casesOf f P ρ z.property with ⟨u,e⟩ | ⟨a,b,s,ha,hb,actual⟩ |
        ⟨_,a,b,c,ha,hb,hc,ab,ac,bc,ea,eb,ec⟩
    · obtain ⟨v,ex,_⟩ := (digits x u e).mp ((row x).mpr (.inl rfl))
      obtain ⟨i,ey,_⟩ := (digits y u e).mp ((row y).mpr (.inr rfl))
      refine .inl ⟨u,v,i,e,ex,ey,fun t => ?_⟩
      have h : edge f P ρ (pair (num 0) t) z.val ↔
          pair (num 0) t = x.val ∨ pair (num 0) t = y.val :=
        hit ⟨_,number f P ρ p hp t⟩
      rw [e,ex,ey,viewed] at h
      exact h.trans (or_congr ⟨fun a => (pair_inj a).2,congrArg (pair (num 0))⟩
        ⟨fun a => (pair_inj a).2,congrArg (pair (num 0))⟩)
    · have both (w : Point f P ρ) : (w.val = a ∨ w.val = b) ↔
          w.val = x.val ∨ w.val = y.val :=
        (actual w.val (prior f P ρ w.property)).symm.trans (hit w)
      have ord := orderOf ((both ⟨a,ha⟩).mp (.inl rfl)) ((both ⟨b,hb⟩).mp (.inr rfl))
        ((both x).mpr (.inl rfl)) ((both y).mpr (.inr rfl))
      rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr (.inl s)
      · exact .inr (.inr s)
    · exact (noThird ab ac bc ((hit ⟨a,ha⟩).mp ea)
        ((hit ⟨b,hb⟩).mp eb) ((hit ⟨c,hc⟩).mp ec)).elim

include hp pos in
theorem layer (k : M) : ∃ a : Point f P ρ, ∀ x : Point f P ρ,
    relation f P ρ x a ↔ Level (TagCut.prior f reader ρ) k x.val :=
  ⟨⟨_,levelName f P ρ p hp pos k⟩,fun x =>
    (read f P ρ p hp pos k x.val).trans ⟨And.right,fun h => ⟨prior f P ρ x.property,h⟩⟩⟩

include tr hp pos in
theorem rows : G.Rows (relation f P ρ) := by
  let T := Probes.test f reader P
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    have hx := TagLevel.mono (le_add_right x.val y.val) (TagLevel.atSelf (TagCut.prior f reader ρ) x.val)
    have hy := TagLevel.mono (le_add_left x.val y.val) (TagLevel.atSelf (TagCut.prior f reader ρ) y.val)
    obtain ⟨z,_,h⟩ := double f P ρ tr p hp pos (add x.val y.val) x y hx hy
    exact ⟨z,h⟩
  · intro a b
    obtain ⟨u,hu⟩ := TagLevel.unionRow f P ρ tr p hp pos (toOld f P ρ a) (toOld f P ρ b)
    obtain ⟨w,hw⟩ := trace f P ρ tr p hp pos u
    exact ⟨w,fun x => (hw x).trans (hu (toOld f P ρ x))⟩
  · intro x
    obtain ⟨a,row⟩ := layer f P ρ p hp pos x.val
    refine ⟨a,(row x).mpr (TagLevel.atSelf _ _),?_⟩
    intro y hy z e
    exact (row z).mpr (TagLevel.down f T ρ tr (x := z.val) (prior f P ρ y.property)
      ((row y).mp hy) e)
  · intro t
    obtain ⟨a,row⟩ := layer f P ρ p hp pos (S (S t.val))
    refine ⟨a,?_⟩
    intro x y hx hy
    have old := prior f P ρ t.property
    have lx := TagLevel.down f T ρ tr (x := x.val) old (TagLevel.atSelf _ t.val) hx
    have ly := TagLevel.down f T ρ tr (x := y.val) old (TagLevel.atSelf _ t.val) hy
    obtain ⟨u,lu,hu⟩ := double f P ρ tr p hp pos t.val x x lx lx
    obtain ⟨v,lv,hv⟩ := double f P ρ tr p hp pos t.val x y lx ly
    obtain ⟨w,lw,hw⟩ := double f P ρ tr p hp pos (S t.val) u v lu lv
    exact ⟨w,(row w).mpr lw,u,v,hu,hv,hw⟩

#print axioms certify
#print axioms number
#print axioms levelName
#print axioms rehead
#print axioms double
#print axioms trace
#print axioms children
#print axioms double_iff
#print axioms rows
end LTF.TOP2.TagAdmit
