import LTF.B.Equations
import LTF.H6.Chains
import LTF.H6.Propositional

/-! Failure of unrestricted K at the exact bottom selector.
The object formula is a Hilbert axiom, with an accepted one-line tape.
The failure holds in every PA model and is independent of any trial.
Keeping any fixed finite number of iterations of the bound fails too. -/
namespace LTF.H6.KFailure
open Laver.Arith
open LTF.A.Model
open Diagonal (Lookup atom)
open Choice (negCode Mask Choices)
open Chains (NonOrd Route)
open Names (domain mem)
open Tower (names selector)
open BoolSigns (kCode)

def pathFm : Nat → Nat → B.Fm
  | 0, i => .mem 0 i
  | n+1, i => .neg (.all (i+1) (.imp (.mem (i+1) i) (.neg (pathFm n (i+1)))))

def denial (n : Nat) : B.Fm := .all 1 (.neg (pathFm n 1))
def axiomK (n : Nat) : B.Fm := .imp (denial n) (.imp (.eq 0 0) (denial n))
def tape (n : Nat) := B.single (.k (denial n) (.eq 0 0)) (axiomK n)

theorem checked (t : B.Theory) (n : Nat) : B.check t (tape n) (axiomK n) = true :=
  B.single_correct rfl

variable {M : Type} [Ops M]

def path : Nat → M → M
  | 0, i => atom 1 (num 0) i
  | n+1, i => negCode (atom 4 (S i) (atom 3 (atom 1 (S i) i) (negCode (path n (S i)))))

def body (n : Nat) : M := negCode (path n (num 1))

def Bounded (n : Nat) (W : Choices M) :=
  ∀ i c e x, W i c e x → lt x (Chains.budget n (S (S (add e c))))

variable [IsPA M] {x y z e i b p s : M} {W : Choices M}

theorem pathCode (n i : Nat) : (num (pathFm n i).code : M) = path n (num i) := by
  induction n generalizing i with
  | zero =>
    simp only [pathFm,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    <;> rfl
  | succ n ih =>
    simp only [pathFm,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons,ih,numeral i]
    <;> rfl

theorem axiomCode (n : Nat) :
    (num (axiomK n).code : M) =
      kCode (atom 4 (num 1) (body n)) (atom 0 (num 0) (num 0)) := by
  simp only [axiomK,denial,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons,pathCode]
  <;> rfl

private theorem differs (i : M) : i ≠ S i := by
  intro e
  exact lt_irrefl _ (e ▸ lt_succ_self i : lt (S i) (S i))

private theorem strict (n : Nat) {u : M} (a : NonOrd x) (du : domain u (num 0))
    (dz : domain z (num 0)) (r : Route n x u) (m : mem u z) : lt u z :=
  Chains.climb (Chains.endpoint n a du r) dz m

/-- A visited path cannot assert any nonexistent chain. Conversely a
path whose endpoint is below the current challenge must be recognized:
each intermediate vertex is smaller than its parent. -/
theorem readPath (f : Mask (names (num 0)) W b p s) (n : Nat)
    (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (a : NonOrd x) (dz : domain z (num 0))
    (seen : mark p (path n i) e) :
    (mark s (path n i) e → Route n x z) ∧
    (lt z b → Route n x z → mark s (path n i) e) := by
  induction n generalizing e i z with
  | zero =>
    have law := ((f _ _ seen).2.1 (num 0) i x z hx hz).2 rfl
    exact ⟨law.mp,fun _ => law.mpr⟩
  | succ n ih =>
    let m := atom 1 (S i) i
    let d := path n (S i)
    let c := atom 3 m (negCode d)
    let q := atom 4 (S i) c
    obtain ⟨cq,sign⟩ := ((f _ _ seen).2.2.1 q).1 rfl
    have bind := (f _ _ cq).2.2.2 (S i) c rfl
    have child {u v : M} (hv : Choice.Next e (S i) u v)
        (cv : mark p c v) :
        mark p d v ∧ (mark s c v ↔ (mem u z → ¬ mark s d v)) := by
      obtain ⟨cm,cn,j⟩ := ((f _ _ cv).2.2.1 m).2 (negCode d) rfl
      obtain ⟨cd,k⟩ := ((f _ _ cn).2.2.1 d).1 rfl
      have l := ((f _ _ cm).2.1 _ _ _ _ hv.1.1 (hv.1.2 i (differs i) z hz)).2 rfl
      exact ⟨cd,j.trans (imp_congr l k)⟩
    constructor
    · intro yes
      obtain ⟨u,du,_,v,hv,cv,bad⟩ := bind.2 (sign.mp yes)
      obtain ⟨cd,fd⟩ := child hv cv
      have fail := fun g => bad (fd.mpr g)
      have edge : mem u z :=
        Classical.byContradiction (fun no => fail (fun l => (no l).elim))
      have pos : mark s d v :=
        Classical.byContradiction (fun no => fail (fun _ => no))
      have old := hv.1.2 _ (Ne.symm (succ_ne_zero _)) _ hx
      exact ⟨u,du,(ih old hv.1.1 du cd).1 pos,edge⟩
    · rintro low ⟨u,du,r,edge⟩
      apply sign.mpr
      intro yes
      have small := lt_trans (strict n a du dz r edge) low
      obtain ⟨v,hv,cv,ok⟩ := bind.1 yes u (.inl small) du
      obtain ⟨cd,fd⟩ := child hv cv
      have old := hv.1.2 _ (Ne.symm (succ_ne_zero _)) _ hx
      exact fd.mp ok edge ((ih old hv.1.1 du cd).2 small r)

private theorem base (dx : domain x (num 0)) :
    Assignment.Admissible (names (num 0)) (pair x (num 0)) := by
  intro i y hy
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [Diagonal.unique hy (Assignment.first _ _)]
    exact dx
  · rw [Assignment.tail] at hy
    rw [Diagonal.unique hy (Assignment.nilValue _)]
    exact Assignment.defaultDomain _

/-- A genuine assignment on a nonordinal makes the first argument of
K unvisitable at a particular challenge. This is stronger than merely
showing that the proof of implication by merging does not apply. -/
theorem fails (n : Nat) (small : Bounded n W) :
    ¬ Choice.Valid (names (num 0)) W (num (axiomK (n+n)).code) := by
  rw [axiomCode]
  intro k
  let c : M := body (n+n)
  obtain ⟨x,dx,a,large⟩ := Chains.large c
  let v := pair x (num 0)
  have hx : Lookup v (num 0) x := Assignment.first x _
  have seen := (BoolSigns.k_iff.mp (k v (base dx))).1
  obtain ⟨z,dz,r⟩ := Chains.witness (n+n) dx
  have visit : ∃ p s, mark p (atom 4 (num 1) c) v ∧ Mask (names (num 0)) W (S z) p s := by
    rcases seen with g|g
    · obtain ⟨p,s,h,_,f⟩ := g (S z)
      exact ⟨p,s,h,f⟩
    · obtain ⟨p,s,h,_,f⟩ := g (S z)
      exact ⟨p,s,h,f⟩
  obtain ⟨p,s,h,f⟩ := visit
  have bind := (f _ _ h).2.2.2 (num 1) c rfl
  by_cases yes : mark s (atom 4 (num 1) c) v
  · obtain ⟨u,hu,cu,ok⟩ := bind.1 yes z (.inl (lt_succ_self _)) dz
    obtain ⟨cd,law⟩ := ((f _ _ cu).2.2.1 (path (n+n) (num 1))).1 rfl
    have old := hu.1.2 _ (Ne.symm B.HeadCheck.oneNe) _ hx
    exact law.mp ok ((readPath f _ old hu.1.1 a dz cd).2 (lt_succ_self _) r)
  · obtain ⟨t,dt,w,u,hu,cu,no⟩ := bind.2 yes
    obtain ⟨cd,law⟩ := ((f _ _ cu).2.2.1 (path (n+n) (num 1))).1 rfl
    have old := hu.1.2 _ (Ne.symm B.HeadCheck.oneNe) _ hx
    have pos := Classical.byContradiction (fun neg => no (law.mpr neg))
    have route := (readPath f _ old hu.1.1 a dt cd).1 pos
    exact lt_asymm (small _ _ _ _ w) (Chains.outgrows n c a dt route large)

theorem actual :
    ¬ Choice.Valid (names (num 0 : M)) (Choice.chart selector) (num (axiomK 4).code) :=
  fails 2 (fun i c e x w => ((Tower.eligible i c e x).mp w).1)

theorem counterexamplePA :
    Proof [] (.neg (Choice.validF selector (.num 0 : Term 0) (.num (axiomK 4).code))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,Choice.sat_valid]
  exact actual

theorem oneLine (n : Nat) :
    PA (B.prfAt (.num (B.tapeCode (tape n))) (.num (axiomK n).code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _ n

/-- The original proof predicate accepts this tape and the actual
height-zero interpretation denies validity of its conclusion.
This is a ground sequent, independent of the suffix conditions on a
particular trial. -/
theorem checkedFailure : PA (.and
    (B.prfAt (.num (B.tapeCode (tape 4))) (.num (axiomK 4).code))
    (.neg (Choice.validF selector (.num 0) (.num (axiomK 4).code)))) :=
  .pair (oneLine 4) counterexamplePA

#print axioms checkedFailure
#print axioms checked
#print axioms readPath
#print axioms fails
#print axioms counterexamplePA
end LTF.H6.KFailure
