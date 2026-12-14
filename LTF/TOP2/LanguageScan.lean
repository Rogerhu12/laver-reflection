import LTF.TOP2.LanguageShape

/-!
# Selecting certified ordered pairs by finite observations

The addresses test each projected coordinate separately and also
test equality between them. Every name of an ordered pair is included
in the scan if its two coordinates pass. An actual cut uses a single
profile table, followed by a certified representative of its trace.
-/
namespace LTF.TOP2.Scan
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.D.Internal.Supply (trial5)
open TagAdmit (Point relation edge)
open TagLevel (reader)
open Path (Ordered addr)
open LabelProfiles (Same)

variable (f : Form 10) {M : Type} [Ops M] (ρ : Fin 8 → M)

abbrev Node := Point f (Q f reflexive) ρ
abbrev R := relation f (Q f reflexive) ρ

def Like (d : M) (x y : Node f ρ) :=
  Same (Probes.probe f reader (Q f reflexive)) ρ d x.val y.val

def Seen (B : M → M → Prop) (z : M) := ∃ x y, Ordered D ρ z x y ∧ B x y

theorem seenDef {B : M → M → Prop} (dB : Definable₂ B) : Definable (Seen ρ B) := by
  have dO : DP (fun e : Fin 3 → M => Ordered D ρ (e 2) (e 1) (e 0)) := by
    apply Cutoff.dp_sat (Path.ordered D) (fun e : Fin 3 → M =>
      ext (e 0) (ext (e 1) (ext (e 2) ρ)))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var (n := 3) 0
    refine Fin.cases ?_ (fun k => ?_) j
    · exact dt_var (n := 3) 1
    refine Fin.cases ?_ (fun l => ?_) k
    · exact dt_var (n := 3) 2
    · exact dt_const (n := 3) (ρ l)
  unfold Definable Seen
  apply dp_ex
  apply dp_ex
  exact dp_and dO (app₂ dB (dt_var (n := 3) 1) (dt_var (n := 3) 0))

variable [IsPA M] (tr : sat ρ trial5.lift.lift.lift)
  (p : M) (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include hp in
theorem seenAt (A : Node f ρ → Node f ρ → Prop) {B : M → M → Prop}
    (agree : ∀ x y : Node f ρ, B x.val y.val ↔ A x y) (z : Node f ρ) :
    Seen ρ B z.val ↔ G.Scan (R f ρ) A z := by
  constructor
  · rintro ⟨x,y,op,h⟩
    obtain ⟨hx,hy⟩ := typed f (Q f reflexive) ρ p hp z op
    let a : Node f ρ := ⟨x,hx⟩
    let b : Node f ρ := ⟨y,hy⟩
    exact ⟨a,b,(agree a b).mp h,(orderedAt f (Q f reflexive) ρ p hp z a b).mp op⟩
  · rintro ⟨x,y,h,op⟩
    exact ⟨x.val,y.val,(orderedAt f (Q f reflexive) ρ p hp z x y).mpr op,
      (agree x y).mpr h⟩

include tr hp pos in
/-- A profile cut only needs stability between certified labels. -/
theorem select (C : Node f ρ → Prop) {U : M → Prop} (dU : Definable U)
    (agree : ∀ x : Node f ρ, U x.val ↔ C x) (d : M)
    (stable : ∀ x y, Like f ρ d x y → C x → C y) :
    G.Slice (R f ρ) C := by
  let P := Q f reflexive
  let T := Probes.test f reader P
  have move (x y : M) (hx : TagAdmit.Admit f P ρ x) (hy : TagAdmit.Admit f P ρ y)
      (same : Same (Probes.probe f reader P) ρ d x y) (h : U x) : U y :=
    (agree ⟨y,hy⟩).mpr (stable ⟨x,hx⟩ ⟨y,hy⟩ same ((agree ⟨x,hx⟩).mp h))
  obtain ⟨q,read⟩ := LabelProfiles.encode (Probes.probe f reader P) ρ
    (TagAdmit.admitDef f P ρ) dU d move
  intro b
  have old := TagAdmit.prior f P ρ b.property
  obtain ⟨a,ha,row⟩ := Intersections.rows f reader T ρ tr p hp pos q b.val old
  obtain ⟨c,trace⟩ := TagAdmit.trace f P ρ tr p hp pos ⟨a,ha⟩
  refine ⟨c,fun x => (trace x).trans ((row x.val).trans (and_congr Iff.rfl ?_))⟩
  have prev := TagAdmit.prior f P ρ x.property
  exact Iff.trans ⟨And.right,fun h => ⟨prev,h⟩⟩
    ((read x.val x.property).trans (agree x))

private def compareBound : M :=
  Probes.bound (addr (S (num 0)) (S (num 0)) (S (Probes.bound (num 1))))

private theorem compare (z w : Node f ρ) (same : Like f ρ compareBound z w) :
    sat (ext z.val (ext (num 0) ρ)) reflexive ↔ sat (ext w.val (ext (num 0) ρ)) reflexive := by
  let n := Probes.bound (num 1 : M)
  let m := addr (S (num 0)) (S (num 0)) (S n)
  have h := Probes.extra f reader (Q f reflexive) ρ m z.val w.val same
  have basic : Same (Probes.probe f reader reflexive) ρ n z.val w.val := by
    intro i hi
    have small : lt (addr (num 0) (num 0) (S i)) m :=
      pair_lt_pair (zero_lt_succ _) (pair_lt_pair (zero_lt_succ _) (succ_lt_succ hi))
    exact (Path.primitiveAt f D reflexive ρ z.val i).symm.trans
      ((h _ small).trans (Path.primitiveAt f D reflexive ρ w.val i))
  exact Probes.extra f reader reflexive ρ (num 1) z.val w.val basic (num 0) zero_lt_one

private theorem equalAt (z x y : Node f ρ) (op : Ordered D ρ z.val x.val y.val) :
    sat (ext z.val (ext (num 0) ρ)) reflexive ↔ x = y := by
  rw [atReflexive]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨a,b⟩ := functional ρ _ _ _ _ _ op h
    exact Subtype.ext (a.trans b.symm)
  · rintro rfl
    exact ⟨x.val,op⟩

def parentBound (d : M) := add compareBound (Probes.bound (Path.window d))

include hp in
/-- Equality at the two endpoints is part of the observation.
The syntactic projection is forced for every duplicate name. -/
theorem project (d : M) (z w x y : Node f ρ) (same : Like f ρ (parentBound d) z w)
    (op : G.OP (R f ρ) x y z) :
    ∃ a b, G.OP (R f ρ) a b w ∧ Like f ρ d x a ∧ Like f ρ d y b ∧ (x = y ↔ a = b) := by
  let P := Q f reflexive
  have read := (orderedAt f P ρ p hp z x y).mpr op
  have eq := compare f ρ z w (fun i hi => same i (lt_of_lt_of_le hi (le_add_right _ _)))
  obtain ⟨i,j,h,l,r⟩ := Path.children f D reflexive ρ (functional ρ) d z.val w.val x.val y.val
    (fun i hi => same i (lt_of_lt_of_le hi (le_add_left _ _))) read
  obtain ⟨hi,hj⟩ := typed f P ρ p hp w h
  let a : Node f ρ := ⟨i,hi⟩
  let b : Node f ρ := ⟨j,hj⟩
  exact ⟨a,b,(orderedAt f P ρ p hp w a b).mp h,l,r,
    (equalAt f ρ z x y read).symm.trans (eq.trans (equalAt f ρ w a b h))⟩

include tr hp pos in
theorem scan (A : Node f ρ → Node f ρ → Prop) {B : M → M → Prop}
    (dB : Definable₂ B) (agree : ∀ x y : Node f ρ, B x.val y.val ↔ A x y) (d : M)
    (stable : ∀ x y a b, Like f ρ d x a → Like f ρ d y b → (x = y ↔ a = b) →
      (A x y ↔ A a b)) : G.Slice (R f ρ) (G.Scan (R f ρ) A) := by
  apply select f ρ tr p hp pos _ (seenDef ρ dB) (seenAt f ρ p hp A agree) (parentBound d)
  rintro z w same ⟨x,y,h,op⟩
  obtain ⟨a,b,pair',l,r,eq⟩ := project f ρ p hp d z w x y same op
  exact ⟨a,b,(stable x y a b l r eq).mp h,pair'⟩

include tr hp pos in
theorem slice (t : Node f ρ) (A : Node f ρ → Node f ρ → Prop) {B : M → M → Prop}
    (dB : Definable₂ B) (agree : ∀ x y : Node f ρ, B x.val y.val ↔ A x y) (d : M)
    (stable : ∀ x y a b, Like f ρ d x a → Like f ρ d y b → (x = y ↔ a = b) →
      (A x y ↔ A a b)) : G.Slice (R f ρ) (G.Scan (R f ρ) (G.Trim (R f ρ) t A)) := by
  let P := Q f reflexive
  let E := edge f P ρ
  have dE : Definable₂ E := LabelProfiles.binary (TagAdmit.edgeForm f P) ρ
  have dTrim : Definable₂ (fun x y => E x t.val ∧ E y t.val ∧ B x y) :=
    dp_and (app₂ dE (dt_var 0) (dt_const t.val))
      (dp_and (app₂ dE (dt_var 1) (dt_const t.val)) dB)
  obtain ⟨e,obs⟩ := Probes.support f reader P ρ tr t.val (TagAdmit.prior f P ρ t.property)
  have hit (x y : Node f ρ) (h : Like f ρ (add d e) x y) :
      R f ρ x t ↔ R f ρ y t :=
    obs x.val y.val (fun i hi => h i (lt_of_lt_of_le hi (le_add_left d e)))
  have keep (x y : Node f ρ) (h : Like f ρ (add d e) x y) : Like f ρ d x y :=
    fun i hi => h i (lt_of_lt_of_le hi (le_add_right d e))
  refine scan f ρ tr p hp pos _ dTrim
    (fun x y => and_congr Iff.rfl (and_congr Iff.rfl (agree x y))) (add d e) ?_
  intro x y a b l r eq
  exact and_congr (hit x a l)
    (and_congr (hit y b r) (stable x y a b (keep x a l) (keep y b r) eq))

#print axioms seenDef
#print axioms seenAt
#print axioms select
#print axioms project
#print axioms scan
#print axioms slice
end LTF.TOP2.Scan
