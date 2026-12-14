import LTF.TOP2.TagExact

/-!
# Moving ordered pairs without changing their observed levels

The observed levels of an ordered pair are an upper segment. If that
segment starts at zero, the row containing the two requested labels
is numeric and both labels are exceptionally small. At a successor
level we reconstruct the pair with precisely the same first level.
When no observed level contains the original pair we choose a level
above both replacement labels and every observation.
-/
namespace LTF.TOP2.TagRecode
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open LTF.E.Coded.PAQuery (least_hit)
open TagLevel (reader Level named)
open TagAdmit (Point relation prior Shape Dbl)
open TagExact (Digit Ready)

variable {M : Type} [Ops M]

def margin (d : M) := add d (pair (num 2) (num 2))

def Visible (f : Form 10) (ρ : Fin 8 → M) (d x y : M) :=
  (lt x (margin d) → x = y) ∧ (Digit x → Digit y) ∧
  ∀ i, lt i d → Level (TagCut.prior f reader ρ) i x → Level (TagCut.prior f reader ρ) i y

def Marked (z : M) := ∃ x y, Shape z x y

variable [IsPA M]

private theorem shapeBounds {z x y : M} (h : Shape z x y) : lt x z ∧ lt y z := by
  obtain ⟨m,b,r,rfl⟩ := h
  let t := TagAdmit.tail x y
  let s := A.Model.pack (fun _ : Fin 3 => (num 0 : M))
  have top : lt (pair x (pair y s)) (Intersections.code m t b r) :=
    lt_trans (snd_lt_pair (num 3) _) (lt_trans (snd_lt_pair m t) (fst_lt_pair _ _))
  exact ⟨lt_trans (fst_lt_pair _ _) top,lt_trans (fst_lt_pair y s) (lt_trans (snd_lt_pair _ _) top)⟩

private theorem tiny {u v w : M} (h : ∀ t, lt t u ↔ t = v ∨ t = w) :
    lt v (num 2) ∧ lt w (num 2) := by
  have one : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  by_cases tall : lt (num 1) u
  · have short := lt_trans (zero_lt_one (M := M)) tall
    have ne : (num 0 : M) ≠ num 1 := fun eq => (by decide : (0 : Nat) ≠ 1) (num_inj.mp eq)
    rcases (h _).mp short with a|a <;> rcases (h _).mp tall with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact ⟨a ▸ zero_lt_two,b ▸ one⟩
    · exact ⟨b ▸ one,a ▸ zero_lt_two⟩
    · exact (ne (a.trans b.symm)).elim
  · have low := lt_of_le_of_lt (le_of_not_lt tall) one
    exact ⟨lt_trans ((h v).mpr (.inl rfl)) low,lt_trans ((h w).mpr (.inr rfl)) low⟩

private theorem notDigit {x y z : M} (s : Shape z x y) : ¬ Digit z := by
  obtain ⟨m,b,r,rfl⟩ := s
  rintro ⟨_,e⟩
  have h := pair_pos m (TagAdmit.tail x y)
  rw [(pair_inj e).1] at h
  exact lt_irrefl _ h

private theorem inside {z x y : M} (d : M) (h : Dbl z x y)
    (small : lt z d ∨ Digit z) : lt x (margin d) ∧ lt y (margin d) := by
  have bounds {a b : M} (s : Shape z a b) : lt a (margin d) ∧ lt b (margin d) := by
    have m : lt z (margin d) :=
      lt_of_lt_of_le (small.resolve_right (notDigit s)) (le_add_right _ _)
    exact ⟨lt_trans (shapeBounds s).1 m,lt_trans (shapeBounds s).2 m⟩
  rcases h with ⟨_,_,_,_,rfl,rfl,hits⟩ | s | s
  · obtain ⟨i,j⟩ := tiny hits
    exact ⟨lt_of_lt_of_le (pair_bound zero_lt_two i) (le_add_left _ _),
      lt_of_lt_of_le (pair_bound zero_lt_two j) (le_add_left _ _)⟩
  · exact bounds s
  · exact ⟨(bounds s).2,(bounds s).1⟩

variable (f P : Form 10) (ρ : Fin 8 → M)
  (tr : sat ρ trial5.lift.lift.lift) (p : M)
  (hp : sat (ext p ρ) (first path)) (pos : lt (num 0) p)

include hp in
private theorem outside {x u v z : Point f P ρ}
    (left : relation f P ρ x u) (right : relation f P ρ x v)
    (row : G.Double (relation f P ρ) u v z) :
    Marked z.val ∧ lt v.val z.val := by
  have no (a : Point f P ρ) (hit : relation f P ρ x a) :
      a.val ≠ pair (num 0) (num 0) := by
    intro e
    change TagAdmit.edge f P ρ x.val a.val at hit
    rw [e] at hit
    obtain ⟨i,_,hi⟩ := (TagLevel.underNumber f
      (Intersections.combine f reader (Probes.test f reader P)) ρ x.val (num 0)).mp hit
    exact not_lt_zero i hi
  rcases (TagAdmit.double_iff f P ρ p hp z u v).mpr row with ⟨j,k,l,_,eu,ev,initial⟩ | s | s
  · have live := lt_of_le_of_lt (zero_le k) ((initial k).mpr (.inl rfl))
    rcases (initial _).mp live with eq|eq
    · exact (no u left (eu.trans (congrArg (pair (num 0)) eq.symm))).elim
    · exact (no v right (ev.trans (congrArg (pair (num 0)) eq.symm))).elim
  · exact ⟨⟨u.val,v.val,s⟩,(shapeBounds s).2⟩
  · exact ⟨⟨v.val,u.val,s⟩,(shapeBounds s).1⟩

include tr hp in
theorem smallPair {x y z : Point f P ρ} (op : G.OP (relation f P ρ) x y z) (d : M) :
    Marked z.val ∧ ((le z.val d ∨ Level (TagCut.prior f reader ρ) (num 0) z.val) →
      lt x.val (margin d) ∧ lt y.val (margin d)) := by
  obtain ⟨u,v,one,both,row⟩ := op
  obtain ⟨tag,below⟩ := outside f P ρ p hp ((one x).mpr (.inl rfl))
    ((both x).mpr (.inl rfl)) row
  refine ⟨tag,fun h => inside d ((TagAdmit.double_iff f P ρ p hp v x y).mpr both) ?_⟩
  rcases h with leq|zero
  · exact .inl (lt_of_lt_of_le below leq)
  · rcases TagLevel.descend f (Probes.test f reader P) ρ tr (x := v.val)
      (prior f P ρ z.property) zero ((row v).mpr (.inr rfl)) with h|⟨i,e,_⟩
    · exact .inr h
    · exact (not_lt_zero i e).elim

include hp in
private theorem firstLayer (z : Point f P ρ) :
    ∃ j, ∀ k, Level (TagCut.prior f reader ρ) k z.val ↔ le j k := by
  let H := fun i => GuardCut.edge f reader ρ z.val (named p i)
  have spec (i : M) : H i ↔ Level (TagCut.prior f reader ρ) i z.val :=
    (TagLevel.read f ρ p hp i z.val).trans ⟨And.right,fun e => ⟨prior f P ρ z.property,e⟩⟩
  have dH : Definable H := by
    let c := pair p (TagFresh.tail (num 0 : M))
    exact app₂ (LabelProfiles.binary (Guard.guarded f reader).edge ρ) (dt_const z.val)
      (dt_pair (dt_const c) (dt_pair (dt_const (num 2)) (dt_var 0)))
  obtain ⟨j,hj,minimal⟩ := least_hit dH ((spec z.val).mpr (TagLevel.atSelf _ _))
  refine ⟨j,fun k => ⟨?_,fun e => TagLevel.mono e ((spec j).mp hj)⟩⟩
  exact fun h => le_of_not_lt (fun e => minimal k e ((spec k).mpr h))

private theorem carry {d k x y : M} (h : Visible f ρ d x y) (low : lt k d)
    (ready : Ready f ρ k x) : Ready f ρ k y := by
  rcases ready with n|⟨i,hi,s⟩
  · exact .inl (h.2.1 n)
  · exact .inr ⟨i,hi,h.2.2 i (lt_trans hi low) s⟩

include tr hp pos in
/-- Small pairs require no change. All other pairs can be moved to
the new names above the bound and at precisely the observed levels. -/
theorem movePair (d : M) {x y a b z : Point f P ρ}
    (op : G.OP (relation f P ρ) x y z)
    (xa : Visible f ρ d x.val a.val) (yb : Visible f ρ d y.val b.val) :
    (x = a ∧ y = b) ∨ ∃ w : Point f P ρ,
      G.OP (relation f P ρ) a b w ∧ Marked z.val ∧ Marked w.val ∧
        lt d z.val ∧ lt d w.val ∧
        ∀ j, lt j d →
          (Level (TagCut.prior f reader ρ) j z.val ↔ Level (TagCut.prior f reader ρ) j w.val) := by
  obtain ⟨tag,low⟩ := smallPair f P ρ tr p hp op d
  by_cases tiny : le z.val d ∨ Level (TagCut.prior f reader ρ) (num 0) z.val
  · exact .inl ⟨Subtype.ext (xa.1 (low tiny).1),Subtype.ext (yb.1 (low tiny).2)⟩
  have high : lt d z.val := Classical.byContradiction (fun e => tiny (.inl (le_of_not_lt e)))
  obtain ⟨i,spec⟩ := firstLayer f P ρ p hp z
  rcases zero_or_succ i with rfl|⟨k,rfl⟩
  · exact (tiny (.inr ((spec _).mpr (le_refl _)))).elim
  apply Or.inr
  by_cases seen : lt k d
  · have h := TagExact.readyOfPair f P ρ tr op ((spec (S k)).mpr (le_refl _))
    obtain ⟨w,big,shape,pairing,layers⟩ := TagExact.ordered f P ρ tr p hp pos k d a b
      (carry f ρ xa seen h.1) (carry f ρ yb seen h.2)
    refine ⟨w,pairing,tag,shape,high,big,fun j _ => (spec j).trans ?_⟩
    exact Iff.trans ⟨lt_of_lt_of_le (lt_succ_self k),succ_le_of_lt⟩ (layers j).symm
  · let n := S (add d (add a.val b.val))
    have da : lt a.val n := lt_succ.mpr (le_trans (le_add_right _ _) (le_add_left _ _))
    have db : lt b.val n := lt_succ.mpr (le_trans (le_add_left _ _) (le_add_left _ _))
    have dn : lt d n := lt_succ.mpr (le_add_right _ _)
    obtain ⟨w,big,shape,pairing,layers⟩ := TagExact.ordered f P ρ tr p hp pos n d a b
      (.inr ⟨_,da,TagLevel.atSelf _ a.val⟩) (.inr ⟨_,db,TagLevel.atSelf _ b.val⟩)
    refine ⟨w,pairing,tag,shape,high,big,fun j hj => (spec j).trans ?_⟩
    exact Iff.trans (iff_of_false (fun e => seen (lt_trans (lt_of_lt_of_le (lt_succ_self k) e) hj))
      (lt_asymm (lt_trans hj dn))) (layers j).symm

#print axioms smallPair
#print axioms movePair
end LTF.TOP2.TagRecode
