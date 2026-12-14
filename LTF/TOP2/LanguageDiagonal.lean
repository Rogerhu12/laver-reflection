import LTF.TOP2.LanguageProfileCut
import LTF.TOP2.TagTwins

/-!
# A necessary distinction for the first raw separation matrix

A copied diagonal pair can have many names. Insert a high range
which contains the entire copy. This retains every old member.
Insert one further range at a numeric label. That range is empty.

The two new names have the same cell and the same primitive edge
mask. Their range masks agree below any prescribed bound. If the
diagonal separation matrix holds, the independent probe must still
distinguish them at a bounded index. In particular a probe which
ignores the range mask cannot work.
-/
namespace LTF.TOP2.Diagonal
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first positive positive_spec positive_unique numeric)
open LTF.G.UnitPA.Coded (data path)
open LTF.D.Internal.Supply (trial5)
open LTF.L1.Rows (rel atRel)
open LTF.H6.Names.Code (sat_alt)
open LTF.B.Fm (Holds setAt)
open Intersections (code combine base)
open TagLevel (reader Point relation Level)
open Quotient.RawCut (diagonal)
open LabelProfiles (Same)

variable {M : Type} [Ops M] [IsPA M]

/-- This is the address alternation in Probes.probe at one tag. -/
private theorem address (ρ : Fin 8 → M) (k : Nat) (A : Form 10) (d x y i : M)
    (hi : lt i d) (same : Same A ρ d x y) :
    let p : Form 10 := .ex (.and
      (.eq (.var 2) (G.UnitPA.pack (.num k) (.var 0))) (rel 3 A 1 0))
    sat (ext x (ext i ρ)) p ↔ sat (ext y (ext i ρ)) p := by
  intro p
  unfold p
  rw [sat_ex,sat_ex]
  apply exists_congr
  intro z
  rw [sat_and,sat_and,atRel 3,atRel 3]
  change (i = pair (num k) z ∧ sat (ext x (ext z ρ)) A) ↔
    (i = pair (num k) z ∧ sat (ext y (ext z ρ)) A)
  have hit (h : i = pair (num k) z) : lt z d :=
    lt_trans (snd_lt_pair (num k) z) (h ▸ hi)
  exact ⟨fun h => ⟨h.1,(same z (hit h.1)).mp h.2⟩,
    fun h => ⟨h.1,(same z (hit h.1)).mpr h.2⟩⟩

variable (f P : Form 10) (ρ : Fin 8 → M)

private theorem large (m t b r : M) : lt r (code m t b r) :=
  lt_trans (snd_lt_pair b r)
    (lt_trans (snd_lt_pair (num 1) (pair b r)) (snd_lt_pair (pair m t) _))

private theorem together (m t b r s d : M) (hr : lt d r) (hs : lt d s)
    (same : Same P ρ d (code m t b r) (code m t b s)) :
    Same (Probes.probe f reader P) ρ d (code m t b r) (code m t b s) := by
  let x := code m t b r
  let y := code m t b s
  have highX : lt d x := lt_trans hr (large m t b r)
  have highY : lt d y := lt_trans hs (large m t b s)
  have eq : Same (.eq (.var 0) (.var 1)) ρ d x y := by
    intro z hz
    change x = z ↔ y = z
    exact ⟨fun e => (lt_asymm highX (e.symm ▸ hz)).elim,
      fun e => (lt_asymm highY (e.symm ▸ hz)).elim⟩
  have edge : Same (Guard.guarded f reader).edge ρ d x y :=
    fun z _ => TagTwins.edgeAt f ρ m t b r s z
  have range : Same (data f reader).range ρ d x y :=
    fun z _ => TagTwins.rangeAt f ρ m t b r s z
  have nums : Same numeric ρ d x y := fun z _ => TagTwins.numericAt ρ m t b r s z
  intro i hi
  simp only [Probes.probe,sat_alt]
  exact or_congr (address ρ 0 (.eq (.var 0) (.var 1)) d x y i hi eq)
    (or_congr (address ρ 1 (Guard.guarded f reader).edge d x y i hi edge)
      (or_congr (address ρ 2 (data f reader).range d x y i hi range)
        (or_congr (address ρ 3 numeric d x y i hi nums) (address ρ 4 P d x y i hi same))))

private def tail : M := TagFresh.tail (num 0 : M)

private theorem rangeAt (m t b r x : M) :
    sat (ext x (ext (code m t b r) ρ)) (data f reader).range ↔
      sat (ext x (ext m ρ)) (data f reader).below := by
  let z := code m t b r
  have top : sat (ext m (ext z ρ)) positive :=
    (positive_spec ..).mpr ⟨t,pair (num 1) (pair b r),rfl⟩
  rw [(data f reader).range_spec]
  constructor
  · rintro ⟨v,tag,h⟩
    obtain rfl := positive_unique ρ m v z top tag
    exact h
  · exact fun h => ⟨m,top,h⟩

private theorem noRange (e x : M) :
    ¬ sat (ext x (ext (pair (num 0) e) ρ)) (data f reader).range := by
  intro h
  obtain ⟨v,tag,_⟩ := ((data f reader).range_spec ..).mp h
  obtain ⟨t,_,eq⟩ := (positive_spec ..).mp tag
  have pos := pair_pos v t
  rw [← (pair_inj eq).1] at pos
  exact lt_irrefl _ pos

variable (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include hp pos in
private theorem oldLabel (m b r : M) : TagCut.prior f reader ρ (code m tail b r) := by
  let c : Fin 7 → M := Fin.cases m (fun _ => num 0)
  let payload := pair (num 1) (pair b r)
  have packed : code m tail b r = pair (A.Model.pack c) payload := rfl
  rw [packed]
  change sat (ext (pair (A.Model.pack c) payload) ρ) (data f reader).old
  exact (TagFresh.oldAt f reader ρ p hp c payload).mpr pos

private def label (m b r : M) : Point f ρ :=
  ⟨code m tail b r,oldLabel f ρ p hp pos m b r⟩

include hp pos in
private theorem atLabel (m b r : M) (good : Intersections.anchored f reader ρ b)
    (x : Point f ρ) :
    let A := base f reader (Probes.test f reader P)
    relation f P ρ x (label f ρ p hp pos m b r) ↔
      sat (ext x.val (ext m ρ)) (data f reader).below ∧
        LabelCollect.All A.edge ρ x.val b ∧ LabelCollect.All A.range ρ x.val r := by
  intro A
  let T := Probes.test f reader P
  have old := (label f ρ p hp pos m b r).property
  exact (GuardCut.old f (combine f reader T) T ρ x.val (code m tail b r) old).symm.trans
    ((Intersections.composite f reader T ρ x.val m tail b r old good).trans
      (and_congr (rangeAt f ρ m tail b r x.val) Iff.rfl))

include hp pos in
private theorem clone (a : Point f ρ) :
    ∃ m b r, Intersections.anchored f reader ρ b ∧
      ∀ x : Point f ρ, relation f P ρ x (label f ρ p hp pos m b r) ↔ relation f P ρ x a := by
  let T := Probes.test f reader P
  obtain ⟨m,b,r,u,old,hu,hit,_,row⟩ :=
    Intersections.intersection f reader T ρ p hp pos a.val a.val a.property
  refine ⟨m,b,r,⟨u,hit,hu⟩,fun x => ?_⟩
  have before := GuardCut.old f (combine f reader T) T ρ x.val a.val a.property
  exact (GuardCut.old f (combine f reader T) T ρ x.val (code m tail b r) old).symm.trans
    ((row x.val).trans ⟨fun h => before.mp h.1,fun h => ⟨before.mpr h,before.mpr h⟩⟩)

include hp pos in
private theorem masks (m b r d e : M) (good : Intersections.anchored f reader ρ b) :
    ∃ R S, lt (add d e) R ∧ lt (add d e) S ∧
      (∀ i, lt i e → (bit R i ↔ bit S i)) ∧
      (∀ x, relation f P ρ x (label f ρ p hp pos m b R) ↔
        relation f P ρ x (label f ρ p hp pos m b r)) ∧
      (∀ x, ¬ relation f P ρ x (label f ρ p hp pos m b S)) := by
  let v := pair (pair p (TagFresh.tail p)) (add d e)
  let w := pair (num 0) e
  obtain ⟨R,plus⟩ := Inst.bit_insert r v
  obtain ⟨S,more⟩ := Inst.bit_insert R w
  have present : bit R v := (plus v).mpr (.inr rfl)
  have also : bit S v := (more v).mpr (.inl present)
  have tall : lt (add d e) v := snd_lt_pair _ _
  refine ⟨R,S,lt_trans tall (Inst.bit_lt present),lt_trans tall (Inst.bit_lt also),?_,?_,?_⟩
  · intro i hi
    refine ⟨fun h => (more i).mpr (.inl h),?_⟩
    intro h
    rcases (more i).mp h with h|eq
    · exact h
    · have high : lt e w := snd_lt_pair _ _
      exact (lt_asymm high (eq ▸ hi)).elim
  · intro x
    refine (atLabel f P ρ p hp pos m b R good x).trans ?_
    refine Iff.trans ?_ (atLabel f P ρ p hp pos m b r good x).symm
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · exact fun h i hi => h i ((plus i).mpr (.inl hi))
    · intro h i hi
      rcases (plus i).mp hi with old|eq
      · exact h i old
      · subst i
        exact (TagFresh.range f reader ρ p (add d e) x.val hp).mpr x.property
  · intro x h
    have reads := ((atLabel f P ρ p hp pos m b S good x).mp h).2.2
    exact noRange f ρ e x.val (reads w ((more w).mpr (.inr rfl)))

private theorem copyPair {α : Type} {r : α → α → Prop} {x y a b : α}
    (same : ∀ u, r u b ↔ r u a) (op : G.OP r x y a) : G.OP r x y b := by
  obtain ⟨l,h,left,right,top⟩ := op
  exact ⟨l,h,left,right,fun u => (same u).trans (top u)⟩

private theorem diagonalAt {α : Type} (r : α → α → Prop) (t x : α) :
    Holds r (setAt (fun _ => t) 0 x) diagonal.body ↔ G.Scan r (G.Trim r t Eq) x :=
  Quotient.RawCut.holds_diagonal (r := r) (θ := setAt (fun _ => t) 0 x)

private theorem miss {α : Type} {r : α → α → Prop} {t x : α}
    (empty : ∀ u, ¬ r u x) : ¬ Holds r (setAt (fun _ => t) 0 x) diagonal.body := by
  intro h
  obtain ⟨_,_,_,a,_,_,_,top⟩ := (diagonalAt r t x).mp h
  exact empty a ((top a).mpr (.inl rfl))

variable (tr : sat ρ trial5.lift.lift.lift)

include tr hp pos in
/-- There must be a fixed cell, primitive mask and probe bound
that distinguish some arbitrarily high modifications, even when
all the inspected initial bits of the two masks agree. -/
theorem requiredOfSingleton
    (singleton : ∀ t u, G.Double (relation f P ρ) u u t →
      G.Slice (relation f P ρ) (G.Scan (relation f P ρ) (G.Trim (relation f P ρ) t Eq))) :
    ∃ m b d, ∀ e, ∃ R S i, lt e R ∧ lt e S ∧
      (∀ j, lt j e → (bit R j ↔ bit S j)) ∧ lt i d ∧
      ¬ (sat (ext (code m (TagFresh.tail (num 0)) b R) (ext i ρ)) P ↔
        sat (ext (code m (TagFresh.tail (num 0)) b S) (ext i ρ)) P) := by
  let r := relation f P ρ
  let u : Point f ρ :=
    ⟨TagLevel.named p (num 0),TagLevel.old f ρ p hp pos (num 0)⟩
  have rows := TagLevel.rows f P ρ tr p hp pos
  obtain ⟨t,ht⟩ := rows.two u u
  obtain ⟨a,op⟩ := rows.op u u
  obtain ⟨m,b,w,good,copied⟩ := clone f P ρ p hp pos a
  let k := code m tail b w
  obtain ⟨a₀,layer⟩ := TagLevel.layer f P ρ p hp pos k
  obtain ⟨c,row⟩ := singleton t u ht a₀
  obtain ⟨d,law⟩ := Probes.support f reader P ρ tr c.val c.property
  refine ⟨m,b,d,fun e => ?_⟩
  obtain ⟨R,S,bigR,bigS,lowBits,copy,empty⟩ := masks f P ρ p hp pos m b w d e good
  let x := label f ρ p hp pos m b R
  let y := label f ρ p hp pos m b S
  have hr := lt_of_le_of_lt (le_add_right d e) bigR
  have hs := lt_of_le_of_lt (le_add_right d e) bigS
  have opX : G.OP r u u x := copyPair copy (copyPair copied op)
  have hit := (ht u).mpr (.inl rfl)
  have yes : G.Scan r (G.Trim r t Eq) x := ⟨u,u,⟨hit,hit,rfl⟩,opX⟩
  have no : ¬ G.Scan r (G.Trim r t Eq) y := fun h => miss empty ((diagonalAt r t y).mpr h)
  have low (s : M) : Level (TagCut.prior f reader ρ) k (code m tail b s) :=
    (TagTwins.level _ k m tail b w s).mp (TagLevel.atSelf _ k)
  have diff : ¬ Same P ρ d x.val y.val := by
    intro agree
    have all := together f P ρ m tail b R S d hr hs agree
    have stable : r x c ↔ r y c := law x.val y.val all
    exact no ((row y).mp (stable.mp ((row x).mpr ⟨(layer x).mpr (low R),yes⟩))).2
  apply Classical.byContradiction
  intro none
  apply diff
  intro i hi
  apply Classical.byContradiction
  intro off
  exact none ⟨R,S,i,lt_of_le_of_lt (le_add_left d e) bigR,
    lt_of_le_of_lt (le_add_left d e) bigS,lowBits,hi,off⟩

include tr hp pos in
theorem required
    (valid : B.Valid (relation f P ρ) (B.ZAx.sep diagonal.body).form) :
    ∃ m b d, ∀ e, ∃ R S i, lt e R ∧ lt e S ∧
      (∀ j, lt j e → (bit R j ↔ bit S j)) ∧ lt i d ∧
      ¬ (sat (ext (code m (TagFresh.tail (num 0)) b R) (ext i ρ)) P ↔
        sat (ext (code m (TagFresh.tail (num 0)) b S) (ext i ρ)) P) := by
  apply requiredOfSingleton f P ρ p hp pos tr
  intro t _ _ A
  obtain ⟨c,row⟩ := separate (p := diagonal.body) valid (fun _ => t) A
  exact ⟨c,fun x => (row x).trans (and_congr Iff.rfl (diagonalAt _ t x))⟩

include tr hp pos in
/-- A probe insensitive to changes of the range mask fails the
literal diagonal matrix. Nothing here excludes arbitrary probes. -/
theorem noDiagonal (blind : ∀ m t b r s i : M,
    sat (ext (code m t b r) (ext i ρ)) P ↔ sat (ext (code m t b s) (ext i ρ)) P) :
    ¬ B.Valid (relation f P ρ) (B.ZAx.sep diagonal.body).form := by
  intro valid
  obtain ⟨m,b,d,distinguish⟩ := required f P ρ p hp pos tr valid
  obtain ⟨R,S,i,_,_,_,_,bad⟩ := distinguish d
  exact bad (blind m _ b R S i)

include tr hp pos in
theorem noTen (blind : ∀ m t b r s i : M,
    sat (ext (code m t b r) (ext i ρ)) P ↔ sat (ext (code m t b s) (ext i ρ)) P) :
    ¬ Interface.RawTenSeparation (relation f P ρ) := by
  intro valid
  have mem : diagonal.body ∈ Interface.rawTenMatrices :=
    List.Mem.head _
  exact noDiagonal f P ρ p hp pos tr blind (valid diagonal.body mem)

include tr hp pos in
theorem constantProbe :
    ¬ Interface.RawTenSeparation (relation f (.eq (.var 0) (.var 0)) ρ) :=
  noTen f (.eq (.var 0) (.var 0)) ρ p hp pos tr (fun _ _ _ _ _ _ =>
    ⟨fun _ => rfl,fun _ => rfl⟩)

#print axioms requiredOfSingleton
#print axioms required
#print axioms noDiagonal
#print axioms noTen
#print axioms constantProbe
end LTF.TOP2.Diagonal
