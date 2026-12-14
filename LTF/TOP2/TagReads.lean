import LTF.TOP2.TagRecode
import LTF.TOP2.LanguageShape
import LTF.LW.Visit

/-!
# Bounded observations for an actual binary read

For a fixed row q the relation it reads on ordered pairs depends on
bounded observations of the two labels and on whether they coincide.
The observation bound is chosen before either label. In particular
it need not bound the arithmetic codes of the pairs in the row.

The independent observation is a static equality test on parsed pair
coordinates. It uses neither the final edge nor similarity.
-/
namespace LTF.TOP2.TagReads
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (Data first positive_spec positive_unique numeric numeric_spec)
open LTF.G.UnitPA.Coded (data path cellBelow number_below positive_below sat_read visit start reading)
open LTF.L1.Rows (un rel atUn atRel)
open LTF.H6.Names.Code (sat_alt)
open TagLevel (reader Level named)
open TagAdmit (Point prior relation edge domain edgeForm admitAt)
open TagRecode (Visible Marked margin)

variable {M : Type} [Ops M]

abbrev test (f : Form 10) := Scan.Q f Scan.reflexive
abbrev Node (f : Form 10) (ρ : Fin 8 → M) := Point f (test f) ρ
abbrev R (f : Form 10) (ρ : Fin 8 → M) := relation f (test f) ρ

def Same (f : Form 10) (ρ : Fin 8 → M) (d : M) (x y : Node f ρ) :=
  LabelProfiles.Same (Probes.probe f reader (test f)) ρ d x.val y.val

/-- Under the bound pair name, the slots are z,x,y,q followed by
the unchanged trial parameters. -/
def reads (f : Form 10) : Form 11 :=
  .ex (.and (un 4 (domain f (test f)) 0)
    (.and (rel 4 (edgeForm f (test f)) 0 3)
      (Path.ternary 4 (Path.ordered Scan.D) 0 1 2)))

variable (f : Form 10) (ρ : Fin 8 → M)

private theorem desc (q : M) :
    Definable₂ (fun x y => sat (ext x (ext y (ext q ρ))) (reads f)) := by
  apply Cutoff.dp_sat (reads f) (fun e : Fin 2 → M => ext (e 0) (ext (e 1) (ext q ρ)))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var (n := 2) 0
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var (n := 2) 1
  · exact dt_const (n := 2) (ext q ρ k)

variable [IsPA M] (tr : sat ρ trial5.lift.lift.lift) (p : M)
  (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include hp in
theorem readsAt (q x y : Node f ρ) :
    sat (ext x.val (ext y.val (ext q.val ρ))) (reads f) ↔ G.Reads (R f ρ) q x y := by
  rw [reads,sat_ex]
  have atName (z : M) :
      sat (ext z (ext x.val (ext y.val (ext q.val ρ))))
        (.and (un 4 (domain f (test f)) 0)
          (.and (rel 4 (edgeForm f (test f)) 0 3)
            (Path.ternary 4 (Path.ordered Scan.D) 0 1 2))) ↔
      TagAdmit.Admit f (test f) ρ z ∧ edge f (test f) ρ z q.val ∧
        Path.Ordered Scan.D ρ z x.val y.val := by
    rw [sat_and,sat_and,atUn 4,atRel 4,Path.atTernary 4]
    exact and_congr (admitAt f (test f) ρ z) Iff.rfl
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨hz,e,op⟩ := (atName z).mp h
    exact ⟨⟨z,hz⟩,e,(Scan.orderedAt f (test f) ρ p hp ⟨z,hz⟩ x y).mp op⟩
  · rintro ⟨z,e,op⟩
    exact ⟨z.val,(atName z.val).mpr ⟨z.property,e,(Scan.orderedAt f (test f) ρ p hp z x y).mpr op⟩⟩

include hp in
theorem represented (q : Node f ρ) :
    ∃ B : M → M → Prop, Definable₂ B ∧
      ∀ x y : Node f ρ, B x.val y.val ↔ G.Reads (R f ρ) q x y :=
  ⟨_,desc f ρ q.val,readsAt f ρ p hp q⟩

private def zeroCell : M := pair (pair (num 0) (num 0)) (num 0)

private theorem atZero (x : M) :
    sat (ext x (ext zeroCell ρ)) (data f reader).range ↔ TagExact.Digit x := by
  have mark : sat (ext (num 0) (ext zeroCell ρ)) G.UnitPA.positive :=
    (positive_spec ..).mpr ⟨num 0,num 0,rfl⟩
  rw [(data f reader).range_spec]
  constructor
  · rintro ⟨m,h,s⟩
    have eq := positive_unique ρ (num 0) m zeroCell mark h
    subst m
    change sat (ext x (ext (num 0) ρ)) (cellBelow (.var 0) (.var 1)) at s
    simp only [cellBelow,sat_ex,sat_and,sat,sat_read,val_lift] at s
    change ∃ a b, x = pair a b ∧
      (a ≠ num 0 → ∃ t, Gets a (num 6) t ∧ lt t (num 0)) at s
    obtain ⟨a,b,e,small⟩ := s
    by_cases h : a = num 0
    · exact ⟨b,e.trans (congrArg (fun i => pair i b) h)⟩
    obtain ⟨i,_,bad⟩ := small h
    exact (not_lt_zero i bad).elim
  · rintro ⟨i,rfl⟩
    exact ⟨num 0,mark,number_below (ext (pair (num 0) i) (ext (num 0) ρ))
      (.var 0) (.var 1) i rfl⟩

private def inspect (p d : M) :=
  let c := pair p (TagFresh.tail (num 0))
  add (margin d) (add (S zeroCell) (pair (S c) (pair (num 3) d)))

private theorem baseBound (p d : M) : le d (inspect p d) :=
  le_trans (le_add_right d (pair (num 2) (num 2))) (le_add_right _ _)

include hp in
private theorem visible (d : M) {x y : Node f ρ} (h : Same f ρ (Probes.bound (inspect p d)) x y) :
    Visible f ρ d x.val y.val := by
  have observed := fun i hi => Probes.observed f reader (test f) ρ
    (inspect p d) x.val y.val i hi h
  refine ⟨fun e => Probes.unique f reader (test f) ρ (inspect p d) x.val y.val
    (lt_of_lt_of_le e (le_add_right _ _)) h,?_,?_⟩
  · have low : lt (zeroCell : M) (inspect p d) :=
      lt_of_lt_of_le (lt_succ_self _) (le_trans (le_add_right _ _) (le_add_left _ _))
    exact fun n => (atZero f ρ y.val).mp
      ((observed _ low).2.2.1.mp ((atZero f ρ x.val).mpr n))
  · intro i hi small
    let c := pair p (TagFresh.tail (num 0))
    have h1 : lt (named p i) (pair (S c) (pair (num 3) d)) :=
      pair_lt_pair (lt_succ_self c) (pair_lt_pair (num_lt.mpr (by decide)) hi)
    have low : lt (named p i) (inspect p d) :=
      lt_of_lt_of_le h1 (le_trans (le_add_left _ _) (le_add_left _ _))
    have hit := (TagLevel.read f ρ p hp i x.val).mpr ⟨prior f (test f) ρ x.property,small⟩
    exact ((TagLevel.read f ρ p hp i y.val).mp ((observed _ low).2.1.mp hit)).2

private theorem notNumeric {x : M} (h : Marked x) (i : M) :
    ¬ sat (ext x (ext i ρ)) numeric := by
  obtain ⟨a,b,m,u,v,rfl⟩ := h
  intro e
  obtain ⟨_,_,eq,_⟩ := (numeric_spec ..).mp e
  have tall := pair_pos m (TagAdmit.tail a b)
  rw [(pair_inj eq).1] at tall
  exact lt_irrefl _ tall

private theorem below {x : M} (h : Marked x) (i : M) :
    sat (ext x (ext i ρ)) (data f reader).below ↔ lt (num 0) i := by
  obtain ⟨a,b,m,u,v,rfl⟩ := h
  let c : Fin 7 → M := ext m (ext (num 3) (ext a (ext b (fun _ => num 0))))
  let x := Intersections.code m (TagAdmit.tail a b) u v
  exact positive_below (ext x (ext i ρ)) (.var 0) (.var 1) c (pair (num 1) (pair u v)) rfl

private theorem ranges {x y : M} (a : Marked x) (b : Marked y) (i : M) :
    sat (ext x (ext i ρ)) (data f reader).range ↔
      sat (ext y (ext i ρ)) (data f reader).range := by
  rw [(data f reader).range_spec,(data f reader).range_spec]
  exact exists_congr (fun j => and_congr Iff.rfl
    ((below f ρ a j).trans (below f ρ b j).symm))

private def answer (x z : M) :=
  Extension.slots ρ (Extension.arrival ρ x z) x (val ρ Data.zero) (val ρ start) z

private theorem moveVisit (z x y : M) (seen : sat (answer ρ x z) visit) :
    sat (answer ρ y z) visit := by
  obtain ⟨c,_,_,_,_,eq,got,move⟩ := LW.visitData (answer ρ x z) seen
  exact move c got (answer ρ y z) rfl rfl eq

private theorem readerMove {d x y : M}
    (same : ∀ j, lt j d →
      (Level (TagCut.prior f reader ρ) j x ↔ Level (TagCut.prior f reader ρ) j y))
    (z : M) (small : lt z d) :
    sat (answer ρ x z) reader ↔ sat (answer ρ y z) reader := by
  unfold answer
  rw [TagLevel.readerAt f,TagLevel.readerAt f]
  apply exists_congr
  intro m
  apply exists_congr
  intro t
  apply exists_congr
  intro j
  have low (e : z = pair (pair m t) (pair (num 2) j)) : lt j d :=
    lt_trans (snd_lt_pair (num 2) j) (lt_trans (snd_lt_pair (pair m t) _) (e ▸ small))
  exact ⟨fun h => ⟨h.1,(same j (low h.1)).mp h.2⟩,
    fun h => ⟨h.1,(same j (low h.1)).mpr h.2⟩⟩

private theorem primitive {d x y : M} (a : Marked x) (b : Marked y)
    (same : ∀ j, lt j d →
      (Level (TagCut.prior f reader ρ) j x ↔ Level (TagCut.prior f reader ρ) j y))
    (z : M) (small : lt z d) :
    GuardCut.edge f reader ρ x z ↔ GuardCut.edge f reader ρ y z := by
  have read : sat (answer ρ x z) (reading reader) ↔ sat (answer ρ y z) (reading reader) := by
    unfold answer
    rw [Extension.sat_reading,Extension.sat_reading]
    exact and_congr
      (imp_congr Iff.rfl ⟨moveVisit ρ z x y,moveVisit ρ z y x⟩)
      (imp_congr Iff.rfl (readerMove f ρ same z small))
  unfold GuardCut.edge
  rw [Guard.edgeAt,Guard.edgeAt,Extension.edgeAt,Extension.edgeAt]
  have num := not_congr (iff_of_false (notNumeric ρ a z) (notNumeric ρ b z))
  exact and_congr (imp_congr num (and_congr (ranges f ρ a b z) read)) (imp_congr num Iff.rfl)

private theorem reflexiveAt {z x y : Node f ρ} (op : Path.Ordered Scan.D ρ z.val x.val y.val)
    (i : M) : sat (ext z.val (ext i ρ)) Scan.reflexive ↔ x = y := by
  rw [Scan.atReflexive]
  constructor
  · rintro ⟨u,h⟩
    have same := Scan.functional ρ z.val x.val y.val u u op h
    exact Subtype.ext (same.1.trans same.2.symm)
  · rintro rfl
    exact ⟨x.val,op⟩

private theorem basic {x y a b z w : Node f ρ} {d : M}
    (op : Path.Ordered Scan.D ρ z.val x.val y.val)
    (op' : Path.Ordered Scan.D ρ w.val a.val b.val)
    (eq : x = y ↔ a = b)
    (sz : Marked z.val) (sw : Marked w.val) (hz : lt d z.val) (hw : lt d w.val)
    (same : ∀ j, lt j d →
      (Level (TagCut.prior f reader ρ) j z.val ↔ Level (TagCut.prior f reader ρ) j w.val)) :
    LabelProfiles.Same (Probes.probe f reader Scan.reflexive) ρ d z.val w.val := by
  have small : LabelProfiles.Same (.eq (.var 0) (.var 1)) ρ d z.val w.val := by
    intro j hj
    change z.val = j ↔ w.val = j
    exact ⟨fun e => (lt_asymm hz (e.symm ▸ hj)).elim,
      fun e => (lt_asymm hw (e.symm ▸ hj)).elim⟩
  have prim : LabelProfiles.Same (Guard.guarded f reader).edge ρ d z.val w.val :=
    primitive f ρ sz sw same
  have rng : LabelProfiles.Same (data f reader).range ρ d z.val w.val :=
    fun j _ => ranges f ρ sz sw j
  have nums : LabelProfiles.Same numeric ρ d z.val w.val :=
    fun j _ => iff_of_false (notNumeric ρ sz j) (notNumeric ρ sw j)
  have extra : LabelProfiles.Same Scan.reflexive ρ d z.val w.val :=
    fun j _ => (reflexiveAt f ρ (z := z) (x := x) (y := y) op j).trans
      (eq.trans (reflexiveAt f ρ (z := w) (x := a) (y := b) op' j).symm)
  intro i hi
  simp only [Probes.probe,sat_alt]
  exact or_congr (Path.address ρ 0 (.eq (.var 0) (.var 1)) d z.val w.val i hi small)
    (or_congr (Path.address ρ 1 (Guard.guarded f reader).edge d z.val w.val i hi prim)
      (or_congr (Path.address ρ 2 (data f reader).range d z.val w.val i hi rng)
        (or_congr (Path.address ρ 3 numeric d z.val w.val i hi nums)
          (Path.address ρ 4 Scan.reflexive d z.val w.val i hi extra))))

private def depth (p d : M) := Probes.bound (inspect p (Probes.bound d))

private theorem narrow {d : M} {x y : Node f ρ} (h : Same f ρ (depth p d) x y) :
    Same f ρ (Probes.bound d) x y :=
  fun i hi => h i (lt_trans (lt_of_lt_of_le hi (baseBound p _)) (snd_lt_pair _ _))

include tr hp pos in
private theorem carry (q : Node f ρ) (d : M)
    (stable : ∀ z w, LabelProfiles.Same (Probes.probe f reader (test f)) ρ d z w →
      (edge f (test f) ρ z q.val ↔ edge f (test f) ρ w q.val))
    (x y a b : Node f ρ) (left : Same f ρ (depth p d) x a)
    (right : Same f ρ (depth p d) y b) (eq : x = y ↔ a = b)
    (h : G.Reads (R f ρ) q x y) : G.Reads (R f ρ) q a b := by
  obtain ⟨z,e,op⟩ := h
  have xa := visible f ρ p hp (Probes.bound d) left
  have yb := visible f ρ p hp (Probes.bound d) right
  rcases TagRecode.movePair f (test f) ρ tr p hp pos (Probes.bound d)
      (x := x) (y := y) (a := a) (b := b) (z := z) op xa yb with
      ⟨rfl,rfl⟩|⟨w,op',sz,sw,hz,hw,levels⟩
  · exact ⟨z,e,op⟩
  · have u := (Scan.orderedAt f (test f) ρ p hp z x y).mpr op
    have v := (Scan.orderedAt f (test f) ρ p hp w a b).mpr op'
    have base := basic f ρ (x := x) (y := y) (a := a) (b := b) (z := z) (w := w)
      u v eq sz sw hz hw levels
    have agrees := Scan.lift f Scan.reflexive ρ d z.val w.val x.val y.val a.val b.val
      u v base (narrow f ρ p left) (narrow f ρ p right)
    exact ⟨w,(stable z.val w.val agrees).mp e,op'⟩

include tr hp pos in
/-- A single bound works for every pair of inputs, without restricting
the intermediate labels that witness a read. -/
theorem support (q : Node f ρ) :
    ∃ d, ∀ x y a b, Same f ρ d x a → Same f ρ d y b → (x = y ↔ a = b) →
      (G.Reads (R f ρ) q x y ↔ G.Reads (R f ρ) q a b) := by
  obtain ⟨d,law⟩ := Probes.support f reader (test f) ρ tr q.val (prior f (test f) ρ q.property)
  refine ⟨depth p d,fun x y a b left right eq => ?_⟩
  have transfer := carry f ρ tr p hp pos q d law
  exact ⟨transfer x y a b left right eq,transfer a b x y
    (fun i hi => (left i hi).symm) (fun i hi => (right i hi).symm) eq.symm⟩

#print axioms readsAt
#print axioms represented
#print axioms support
end LTF.TOP2.TagReads
