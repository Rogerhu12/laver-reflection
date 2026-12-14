import LTF.TOP2.TagAdmit

/-!
# Marked doubletons with a prescribed first level

Use exactly two bits in the edge mask. One selects the old anchor.
The other selects the fresh arithmetic test of equality to either
of the two names. Only the former contributes to the level.
An extra range containing every old name raises the code above any
given observation bound without changing the resulting row.
-/
namespace LTF.TOP2.TagExact
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first positive positive_spec unique_first)
open LTF.G.UnitPA.Coded (path data)
open LTF.E.Coded.PAQuery (openTrial8 descriptor input)
open Intersections (code base combine)
open TagLevel (reader Level Native named)
open TagAdmit (Point relation edge prior Shape Admit)

variable {M : Type} [Ops M]

def Digit (z : M) := ∃ i, z = pair (num 0) i

def Ready (f : Form 10) (ρ : Fin 8 → M) (k z : M) :=
  Digit z ∨ ∃ j, lt j k ∧ Level (TagCut.prior f reader ρ) j z

variable [IsPA M]

private theorem twoBits (a w : M) : ∃ b, ∀ u, bit b u ↔ u = a ∨ u = w := by
  obtain ⟨s,h⟩ := Inst.bit_insert (num 0) a
  obtain ⟨b,g⟩ := Inst.bit_insert s w
  refine ⟨b,fun u => (g u).trans (or_congr ?_ Iff.rfl)⟩
  exact (h u).trans ⟨fun k => k.elim (fun e => (not_lt_zero u (Inst.bit_lt e)).elim) id,Or.inr⟩

private theorem exactLevel {U : M → Prop} {a w b : M} (old : U a) (fresh : ¬ U w)
    (bits : ∀ u, bit b u ↔ u = a ∨ u = w) (m t r k : M) :
    Level U k (code m t b r) ↔ Native k a := by
  have hit := (bits a).mpr (.inl rfl)
  constructor
  · rintro (⟨no,_⟩|⟨i,v,c,s,u,e,h,hu,small⟩)
    · exact (no ⟨m,t,b,r,a,rfl,hit,old⟩).elim
    · have eq : b = c := (pair_inj (pair_inj (pair_inj e).2).2).1
      rcases (bits u).mp (eq.symm ▸ h) with rfl | rfl
      · exact small
      · exact (fresh hu).elim
  · exact fun h => .inr ⟨m,t,b,r,a,rfl,hit,old,h⟩

variable (f P : Form 10) (ρ : Fin 8 → M)
  (tr : sat ρ trial5.lift.lift.lift) (p : M)
  (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include tr hp in
private theorem question (x y : M) :
    ∃ w, ¬ TagCut.prior f reader ρ w ∧
      ∀ u, TagCut.prior f reader ρ u →
        (sat (ext u (ext w ρ)) (base f reader (Probes.test f reader P)).edge ↔
          u = x ∨ u = y) := by
  let F := fun u => u = x ∨ u = y
  have dF : Definable F := by
    unfold F
    definable
  have dOld : Definable (TagCut.prior f reader ρ) :=
    I.Translate.PAInd.definableAt ρ (data f reader).old
  let d := add (S x) (S y)
  have small (u : M) (h : F u) : lt u d := by
    rcases h with rfl|rfl
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_right _ _)
    · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)
  have loc (u v : M) (h : LabelProfiles.Same (Probes.probe f reader P) ρ (Probes.bound d) u v)
      (e : F u) : F v :=
    Probes.unique f reader P ρ d u v (small u e) h ▸ e
  obtain ⟨q,hq⟩ := LabelProfiles.encode (Probes.probe f reader P) ρ dOld dF
    (Probes.bound d) (fun u v _ _ => loc u v)
  obtain ⟨σ,_,trial,_⟩ := openTrial8 ρ tr
  let T := Probes.test f reader P
  let w := pair (pair p (TagFresh.tail p)) (pair (descriptor (input σ)) q)
  have out := GuardCut.output f reader T ρ (u := input σ) trial p hp q
  exact ⟨w,out.1,fun u hu =>
    (out.2 u).trans (Iff.trans ⟨And.right,fun h => ⟨hu,h⟩⟩ (hq u hu))⟩

include hp in
private theorem rangeMask (d : M) :
    ∃ r, lt d r ∧ ∀ u, TagCut.prior f reader ρ u →
      LabelCollect.All (data f reader).range ρ u r := by
  let v := pair (pair p (TagFresh.tail p)) d
  obtain ⟨r,bits⟩ := Inst.bit_insert (num 0) v
  have present : bit r v := (bits v).mpr (.inr rfl)
  refine ⟨r,lt_trans (snd_lt_pair _ _) (Inst.bit_lt present),?_⟩
  intro u hu i hi
  rcases (bits i).mp hi with h | rfl
  · exact (not_lt_zero _ (Inst.bit_lt h)).elim
  · exact (TagFresh.range f reader ρ p d u hp).mpr hu

include hp in
private theorem inRange (masks t r u : M) (hu : TagCut.prior f reader ρ u) :
    sat (ext u (ext (code p t masks r) ρ)) (data f reader).range := by
  obtain ⟨i,hi,inside⟩ := ((data f reader).old_spec ρ u).mp hu
  obtain rfl := unique_first path ρ p i hp hi
  refine ((data f reader).range_spec ..).mpr ⟨_,?_,inside⟩
  exact (positive_spec ..).mpr ⟨t,pair (num 1) (pair masks r),rfl⟩

include tr hp pos in
/-- The promised anchor is a primitive parent, even though the new
doubleton is read by the final composite edge. -/
theorem anchored (a : M) (old : TagCut.prior f reader ρ a) (d : M)
    (x y : Point f P ρ)
    (hx : GuardCut.edge f reader ρ x.val a) (hy : GuardCut.edge f reader ρ y.val a) :
    ∃ z : Point f P ρ, lt d z.val ∧ Shape z.val x.val y.val ∧
      G.Double (relation f P ρ) x y z ∧
      ∀ j, Level (TagCut.prior f reader ρ) j z.val ↔ Native j a := by
  let T := Probes.test f reader P
  obtain ⟨w,hw,asked⟩ := question f P ρ tr p hp x.val y.val
  obtain ⟨b,bits⟩ := twoBits a w
  obtain ⟨r,big,all⟩ := rangeMask f ρ p hp d
  let t := TagAdmit.tail x.val y.val
  let z := code p t b r
  let c : Fin 7 → M := ext p (ext (num 3) (ext x.val (ext y.val (fun _ => num 0))))
  have held : TagCut.prior f reader ρ z :=
    (TagFresh.oldAt f reader ρ p hp c (pair (num 1) (pair b r))).mpr pos
  have keep : Intersections.anchored f reader ρ b := ⟨a,(bits a).mpr (.inl rfl),old⟩
  have spec (u : M) (hu : TagCut.prior f reader ρ u) :
      edge f P ρ u z ↔ u = x.val ∨ u = y.val := by
    refine (GuardCut.old f (combine f reader T) T ρ u z held).symm.trans ?_
    refine (Intersections.composite f reader T ρ u p t b r held keep).trans ?_
    constructor
    · exact fun h => (asked u hu).mp (h.2.1 w ((bits w).mpr (.inr rfl)))
    · intro e
      refine ⟨inRange f ρ p hp b t r u hu,?_,all u hu⟩
      intro v hv
      rcases (bits v).mp hv with rfl|rfl
      · apply (GuardCut.old f reader T ρ u _ old).mpr
        rcases e with rfl|rfl
        · exact hx
        · exact hy
      · exact (asked u hu).mpr e
  have shape : Shape z x.val y.val := ⟨p,b,r,rfl⟩
  have cert := TagAdmit.certify f P ρ held
    (.inr (.inl ⟨x.val,y.val,shape,x.property,y.property,spec⟩))
  have high : lt d z := lt_trans big (lt_trans (snd_lt_pair b r)
    (lt_trans (snd_lt_pair (num 1) (pair b r)) (snd_lt_pair (pair p t) _)))
  exact ⟨⟨z,cert⟩,high,shape,
    (TagAdmit.double_iff f P ρ p hp ⟨z,cert⟩ x y).mp (.inr (.inl shape)),
    exactLevel old hw bits p t r⟩

private theorem nativeAt (p k j : M) : Native j (named p k) ↔ lt k j := by
  constructor
  · exact fun h => h p (TagFresh.tail (num 0)) k rfl
  · intro h a t i e
    have eq : k = i := (pair_inj (pair_inj e).2).2
    exact eq ▸ h

include tr hp pos in
theorem successor (k d : M) (x y : Point f P ρ)
    (hx : Level (TagCut.prior f reader ρ) k x.val)
    (hy : Level (TagCut.prior f reader ρ) k y.val) :
    ∃ z : Point f P ρ, lt d z.val ∧ Shape z.val x.val y.val ∧
      G.Double (relation f P ρ) x y z ∧
      ∀ j, Level (TagCut.prior f reader ρ) j z.val ↔ lt k j := by
  have atX := (TagLevel.read f ρ p hp k x.val).mpr ⟨prior f P ρ x.property,hx⟩
  have atY := (TagLevel.read f ρ p hp k y.val).mpr ⟨prior f P ρ y.property,hy⟩
  obtain ⟨z,big,shape,row,levels⟩ := anchored f P ρ tr p hp pos (named p k)
    (TagLevel.old f ρ p hp pos k) d x y atX atY
  exact ⟨z,big,shape,row,fun j => (levels j).trans (nativeAt p k j)⟩

include tr hp pos in
/-- At level zero use a numeric anchor above both indices. There
is no restriction on the size of these two internal numbers. -/
theorem zero (d : M) (x y : Point f P ρ) (hx : Digit x.val) (hy : Digit y.val) :
    ∃ z : Point f P ρ, lt d z.val ∧ Shape z.val x.val y.val ∧
      G.Double (relation f P ρ) x y z ∧ ∀ j, Level (TagCut.prior f reader ρ) j z.val := by
  obtain ⟨i,ex⟩ := hx
  obtain ⟨j,ey⟩ := hy
  let v := S (add i j)
  let a := pair (num 0) v
  have hi : lt i v := lt_succ.mpr (le_add_right i j)
  have hj : lt j v := lt_succ.mpr (le_add_left i j)
  have hitX := (TagLevel.underNumber f reader ρ x.val v).mpr ⟨i,ex,hi⟩
  have hitY := (TagLevel.underNumber f reader ρ y.val v).mpr ⟨j,ey,hj⟩
  obtain ⟨z,big,shape,row,levels⟩ := anchored f P ρ tr p hp pos a
    (TagMarker.number f reader ρ p hp v) d x y hitX hitY
  refine ⟨z,big,shape,row,fun k => (levels k).mpr ?_⟩
  intro m t l e
  have h := pair_pos m t
  rw [← (pair_inj e).1] at h
  exact (lt_irrefl _ h).elim

private theorem below {k x : M} (h : Ready f ρ (S k) x) :
    Level (TagCut.prior f reader ρ) k x := by
  rcases h with ⟨i,rfl⟩ | ⟨j,hj,mem⟩
  · exact TagLevel.number _ _ _
  · exact TagLevel.mono (lt_succ.mp hj) mem

private theorem onlyDigit {x : M} (h : Ready f ρ (num 0) x) : Digit x :=
  h.elim id (fun ⟨j,hj,_⟩ => (not_lt_zero j hj).elim)

include tr hp pos in
private theorem inner (k : M) (x y : Point f P ρ) (hx : Ready f ρ k x.val)
    (hy : Ready f ρ k y.val) :
    ∃ u : Point f P ρ, Level (TagCut.prior f reader ρ) k u.val ∧
      G.Double (relation f P ρ) x y u := by
  rcases zero_or_succ k with rfl|⟨j,rfl⟩
  · obtain ⟨u,_,_,row,all⟩ := zero f P ρ tr p hp pos (num 0) x y
      (onlyDigit f ρ hx) (onlyDigit f ρ hy)
    exact ⟨u,all _,row⟩
  · exact TagAdmit.double f P ρ tr p hp pos j x y (below f ρ hx) (below f ρ hy)

include tr in
theorem readyOfPair {x y z : Point f P ρ} {k : M}
    (op : G.OP (relation f P ρ) x y z)
    (low : Level (TagCut.prior f reader ρ) (S k) z.val) :
    Ready f ρ k x.val ∧ Ready f ρ k y.val := by
  obtain ⟨u,v,_,both,row⟩ := op
  let T := Probes.test f reader P
  have hv : Ready f ρ (S k) v.val := TagLevel.descend f T ρ tr (x := v.val)
    (prior f P ρ z.property) low ((row v).mpr (.inr rfl))
  have down := below f ρ hv
  have old := prior f P ρ v.property
  exact ⟨TagLevel.descend f T ρ tr (x := x.val) old down ((both x).mpr (.inl rfl)),
    TagLevel.descend f T ρ tr (x := y.val) old down ((both y).mpr (.inr rfl))⟩

include tr hp pos in
/-- For every positive level this realizes precisely the possible
ordered pairs, with a representative absent from all lower levels. -/
theorem ordered (k d : M) (x y : Point f P ρ) (hx : Ready f ρ k x.val)
    (hy : Ready f ρ k y.val) :
    ∃ z : Point f P ρ, lt d z.val ∧ (∃ a b, Shape z.val a b) ∧
      G.OP (relation f P ρ) x y z ∧
      ∀ j, Level (TagCut.prior f reader ρ) j z.val ↔ lt k j := by
  obtain ⟨u,hu,one⟩ := inner f P ρ tr p hp pos k x x hx hx
  obtain ⟨v,hv,both⟩ := inner f P ρ tr p hp pos k x y hx hy
  obtain ⟨z,big,shape,row,levels⟩ := successor f P ρ tr p hp pos k d u v hu hv
  exact ⟨z,big,⟨u.val,v.val,shape⟩,⟨u,v,one,both,row⟩,levels⟩

#print axioms anchored
#print axioms successor
#print axioms zero
#print axioms readyOfPair
#print axioms ordered
end LTF.TOP2.TagExact
