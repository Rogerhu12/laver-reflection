import LTF.B.Ar
import LTF.B.Wire

/-!
# A numerical program for all Hilbert tapes

The two subroutines test formulas and individual axiom origins. The program
below handles the remaining rule shapes, reconstruction of all metadata,
references to earlier lines, the scan, and the final conclusion check.
The scan starts at the newest line. If a check fails it stays on precisely
that suffix. Thus reaching zero after the original code many iterations
certifies all the checks, including those in an unused part of a tape.
-/
namespace LTF.B.Raw
namespace TapeAux

def eqT (a b : A) := A.ite a b (.lit 1) (.lit 0)
def both (a b : A) := A.ite a (.lit 1) b (.lit 0)
def either (a b : A) := A.ite a (.lit 1) (.lit 1) b

theorem eqT_iff (a b : A) (x : Nat) :
    (eqT a b).run x = 1 ↔ a.run x = b.run x := by simp [eqT]

theorem both_iff (a b : A) (x : Nat) :
    (both a b).run x = 1 ↔ a.run x = 1 ∧ b.run x = 1 := by
  simp only [both, A.run_ite, A.run_lit]
  by_cases h : a.run x = 1 <;> simp [h]

theorem either_iff (a b : A) (x : Nat) :
    (either a b).run x = 1 ↔ a.run x = 1 ∨ b.run x = 1 := by
  simp only [either, A.run_ite, A.run_lit]
  by_cases h : a.run x = 1 <;> simp [h]

def ref (p i : Nat) := left (hd (iterN tl p i))
def third (a : Nat) := right (tl a)

theorem node_left (t a : Nat) (xs : List Nat) : left (node t (a :: xs)) = a := by
  simp only [left, node, tl_cons, encList, hd_cons, id_eq]

theorem node_right (t a b : Nat) (xs : List Nat) :
    right (node t (a :: b :: xs)) = b := by
  simp only [right, node, tl_cons, encList, hd_cons, id_eq]

theorem node_third (t a b c : Nat) (xs : List Nat) :
    third (node t (a :: b :: c :: xs)) = c := by
  simp only [third, right, node, tl_cons, encList, hd_cons, id_eq]

theorem ref_iff (p : Tape) (i : Nat) (a : Fm) :
    ref (tapeCode p) i = a.code ↔ refAt p i = some a := by
  induction p generalizing i with
  | nil =>
    have h0 : iterN tl 0 i = 0 := iterN_fixed tl_zero i
    have nz : 0 ≠ a.code := Nat.ne_of_lt a.code_pos
    simp [ref, tapeCode, encList, h0, left, nz, refAt]
  | cons l p ih =>
    change ref (cons l.code (tapeCode p)) i = _ ↔ _
    cases i with
    | zero =>
      simp only [ref, iterN, hd_cons, Line.code, node_left, Fm.code_inj]
      simp [refAt]
    | succ i =>
      rw [ref, iterN_step, tl_cons]
      exact ih i

/-- Input x is the entire current suffix. Its head is the line, and
its tail is the list against which line references are interpreted. -/
def good (wf ax : A) : A :=
  let l := A.id.hd
  let p := A.id.tl
  let q := l.child
  let r := l.tl.child
  let i := r.child
  let j := r.tl.child
  let a := r.tl.tl.child
  let read (u : A) := (A.atPos p u).child
  let origin := both (eqT r (.tag 0 [i])) (ax.comp (.pair i q))
  let mp := both (eqT r (.tag 1 [i,j,a])) (both (wf.comp a)
    (both (eqT (read i) (.tag 3 [a,q])) (eqT (read j) a)))
  let gen := both (eqT r (.tag 2 [i,j,a])) (both (wf.comp a)
    (both (eqT (read i) a) (eqT q (.tag 4 [j,a]))))
  both (eqT l (.tag 0 [q,r])) (both (wf.comp q) (either origin (either mp gen)))

def ruleOK (wf ax : A) (p q r : Nat) : Prop :=
  let i := left r
  let j := right r
  let a := third r
  (r = node 0 [i] ∧ ax.run (cons i q) = 1) ∨
  (r = node 1 [i,j,a] ∧ wf.run a = 1 ∧ ref p i = node 3 [a,q] ∧ ref p j = a) ∨
  (r = node 2 [i,j,a] ∧ wf.run a = 1 ∧ ref p i = a ∧ q = node 4 [j,a])

theorem good_iff (wf ax : A) (x : Nat) :
    (good wf ax).run x = 1 ↔
      hd x = node 0 [left (hd x),right (hd x)] ∧ wf.run (left (hd x)) = 1 ∧
        ruleOK wf ax (tl x) (left (hd x)) (right (hd x)) := by
  simp only [good, both_iff, eqT_iff, either_iff, A.run_comp, A.run_pair, A.run_tag,
    A.atPos, A.child, A.run_hd, A.run_tl, A.run_id, A.run_iter, List.map_cons,
    List.map_nil]
  rfl

section Verification
variable (e : Unary) (wf ax : A)
variable (wf_iff : ∀ n : Nat, wf.run n = 1 ↔ ∃ a : Fm, n = a.code)
variable (ax_iff : ∀ o q : Nat, ax.run (cons o q) = 1 ↔
  ∃ v : Origin, ∃ a : Fm, o = v.code ∧ q = a.code ∧ v.read (.te e) = some a)
include wf_iff ax_iff

theorem rule_iff (p : Tape) (b : Fm) (r : Nat) :
    ruleOK wf ax (tapeCode p) b.code r ↔
      ∃ u : Rule, r = u.code ∧ (Line.mk b u).ok (.te e) p = true := by
  constructor
  · intro h
    rcases h with ⟨hr,hax⟩ | ⟨hr,ha,hi,hj⟩ | ⟨hr,ha,hi,hq⟩
    · obtain ⟨v,a,hv,hb,hok⟩ := (ax_iff _ _).mp hax
      cases Fm.code_inj.mp hb
      refine ⟨.ax v, ?_, ?_⟩
      · rw [Rule.code, ← hv]; exact hr
      · exact decide_eq_true hok
    · obtain ⟨a,he⟩ := (wf_iff _).mp ha
      refine ⟨.mp (left r) (right r) a, ?_, ?_⟩
      · rw [Rule.code, ← he]; exact hr
      · rw [he] at hi hj
        exact decide_eq_true (And.intro ((ref_iff p _ (.imp a b)).mp hi)
          ((ref_iff p _ a).mp hj))
    · obtain ⟨a,he⟩ := (wf_iff _).mp ha
      refine ⟨.gen (left r) (right r) a, ?_, ?_⟩
      · rw [Rule.code, ← he]; exact hr
      · rw [he] at hi hq
        exact decide_eq_true (And.intro ((ref_iff p _ a).mp hi)
          (Fm.code_inj.mp (show b.code = (Fm.all (right r) a).code from hq)))
  · rintro ⟨u,rfl,h⟩
    cases u with
    | ax v =>
      simp only [Line.ok, decide_eq_true_eq] at h
      exact Or.inl ⟨by rw [Rule.code, node_left],
        (ax_iff _ _).mpr ⟨v,b,by rw [Rule.code, node_left],rfl,h⟩⟩
    | mp i j a =>
      simp only [Line.ok, decide_eq_true_eq] at h
      simp only [ruleOK, Rule.code, node_left, node_right, node_third]
      exact Or.inr (Or.inl ⟨trivial, (wf_iff _).mpr ⟨a,rfl⟩,
        (ref_iff p i (.imp a b)).mpr h.1, (ref_iff p j a).mpr h.2⟩)
    | gen i x a =>
      simp only [Line.ok, decide_eq_true_eq] at h
      simp only [ruleOK, Rule.code, node_left, node_right, node_third]
      exact Or.inr (Or.inr ⟨trivial, (wf_iff _).mpr ⟨a,rfl⟩,
        (ref_iff p i a).mpr h.1, congrArg Fm.code h.2⟩)

theorem good_cons (l : Nat) (p : Tape) :
    (good wf ax).run (cons l (tapeCode p)) = 1 ↔
      ∃ u : Line, l = u.code ∧ u.ok (.te e) p = true := by
  rw [good_iff, hd_cons, tl_cons, wf_iff]
  constructor
  · rintro ⟨hl,⟨a,ha⟩,hr⟩
    rw [ha] at hr
    obtain ⟨u,hu,ho⟩ := (rule_iff e wf ax wf_iff ax_iff p a _).mp hr
    refine ⟨⟨a,u⟩, ?_, ho⟩
    rw [Line.code, ← ha, ← hu]
    exact hl
  · rintro ⟨⟨b,u⟩,rfl,h⟩
    simp only [Line.code, node_left, node_right]
    exact ⟨trivial,⟨b,rfl⟩,(rule_iff e wf ax wf_iff ax_iff p b _).mpr ⟨u,rfl,h⟩⟩

def pop (wf ax : A) : A := .ite (good wf ax) (.lit 1) A.id.tl A.id

omit wf_iff ax_iff in
theorem pop_zero : (pop wf ax).run 0 = 0 := by
  simp [pop]

theorem scan_iff (x n : Nat) (h : x ≤ n) :
    iterN (pop wf ax).run x n = 0 ↔ ∃ p : Tape, x = tapeCode p ∧ scan (.te e) p = true := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst x
    exact ⟨fun _ => ⟨[],rfl,rfl⟩, fun _ => rfl⟩
  | succ n ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨fun _ => ⟨[],rfl,rfl⟩,fun _ => iterN_fixed (pop_zero wf ax) _⟩
    rw [iterN_step]
    by_cases hc : (good wf ax).run x = 1
    · have hp : (pop wf ax).run x = tl x := by
        simp only [pop, A.run_ite, A.run_lit, A.run_tl, A.run_id, hc, ite_true]
      rw [hp, ih (tl x) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (tl_lt hx) h))]
      constructor
      · rintro ⟨p,ht,hs⟩
        have hc' : (good wf ax).run (cons (hd x) (tapeCode p)) = 1 := by
          rw [← ht, cons_hd_tl hx]; exact hc
        obtain ⟨u,hu,ho⟩ := (good_cons e wf ax wf_iff ax_iff _ _).mp hc'
        refine ⟨u :: p, ?_, Bool.and_eq_true_iff.mpr ⟨hs,ho⟩⟩
        change x = cons u.code (tapeCode p)
        rw [← hu, ← ht, cons_hd_tl hx]
      · rintro ⟨p,rfl,hs⟩
        cases p with
        | nil => exact False.elim (hx rfl)
        | cons u p =>
          exact ⟨p,tl_cons _ _,(Bool.and_eq_true_iff.mp hs).1⟩
    · have hp : (pop wf ax).run x = x := by
        simp only [pop, A.run_ite, A.run_lit, A.run_id, hc, ite_false]
      rw [hp, iterN_fixed hp]
      constructor
      · exact fun h₀ => False.elim (hx h₀)
      · rintro ⟨p,rfl,hs⟩
        cases p with
        | nil => exact False.elim (hx rfl)
        | cons u p =>
          exact False.elim (hc ((good_cons e wf ax wf_iff ax_iff u.code p).mpr
            ⟨u,rfl,(Bool.and_eq_true_iff.mp hs).2⟩))

end Verification

end TapeAux
open TapeAux

/-- Input is the pair of a complete tape and the claimed conclusion. -/
def raw (wf ax : A) : A :=
  let d := A.id.hd
  .ite d (.lit 0) (.lit 0)
    (both (eqT (.iter (pop wf ax) d d) (.lit 0)) (eqT d.hd.child A.id.tl))

theorem raw_iff (e : Unary) (wf ax : A)
    (wf_iff : ∀ n : Nat, wf.run n = 1 ↔ ∃ a : Fm, n = a.code)
    (ax_iff : ∀ o q : Nat, ax.run (cons o q) = 1 ↔
      ∃ v : Origin, ∃ a : Fm, o = v.code ∧ q = a.code ∧ v.read (.te e) = some a)
    (d q : Nat) : (raw wf ax).run (cons d q) = 1 ↔ Prf (.te e) d q = true := by
  simp only [raw, A.run_ite, A.run_lit, A.run_hd, A.run_id, hd_cons]
  rw [Prf_iff]
  by_cases hd : d = 0
  · subst d
    rw [ite_eq_left (rfl : (0 : Nat) = 0)]
    constructor
    · intro h; contradiction
    · rintro ⟨p,a,hp,_,ha⟩
      cases p with
      | nil => simp [check, refAt] at ha
      | cons l p => exact False.elim (cons_ne_zero l.code (tapeCode p) hp.symm)
  rw [ite_eq_right hd, both_iff, eqT_iff, eqT_iff]
  simp only [A.run_lit, A.run_iter, A.run_hd, A.run_tl, A.run_id, hd_cons, tl_cons, A.child]
  rw [scan_iff e wf ax wf_iff ax_iff d d (Nat.le_refl _)]
  constructor
  · rintro ⟨⟨p,rfl,hs⟩,hq⟩
    cases p with
    | nil => exact False.elim (hd rfl)
    | cons l p =>
      have eq : q = l.out.code := by
        change left (B.hd (cons l.code (tapeCode p))) = q at hq
        rw [hd_cons, Line.code, node_left] at hq
        exact hq.symm
      exact ⟨l::p,l.out,rfl,eq,check_iff.mpr ⟨hs,rfl⟩⟩
  · rintro ⟨p,a,rfl,rfl,h⟩
    exact ⟨⟨p,rfl,(check_iff.mp h).1⟩, (ref_iff p 0 a).mpr (check_iff.mp h).2⟩

end LTF.B.Raw
