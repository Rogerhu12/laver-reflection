import LTF.D.Trial
import LTF.G.UnitRecord

/-! Move the initial cell along the synchronized row, keeping the
original trial parameters and the remaining suffix of the trial. -/
namespace LTF.G.UnitIterate
open Laver Laver.Columns

def iter (s P : Nat) (c : D.Cell) : Nat → D.Cell
  | 0 => c
  | j+1 => D.Cell.map s P (iter s P c j)

def suffix (T : Nat → Col) (n : Nat) : Nat → Col := fun j => T (n+j)

variable {s H len a P n : Nat} {T : Nat → Col} {c d : D.Cell}
    (w : D.Trial s H len a P T c d)
include w

theorem tail (hn : n ≤ len) :
    Sync s H (len-n) (gamma s a) P (suffix T n) := by
  refine ⟨w.chain.row,w.chain.member,?_,?_,?_⟩
  · intro i hi
    exact w.chain.usable (n+i) (by omega)
  · intro i hi
    exact w.chain.edges (n+i) (by omega)
  · intro i hi
    exact w.chain.move (n+i) (by omega)

theorem at_column (hn : n ≤ len) :
    D.Positive (gamma s a H) (T n 0) (iter s P c n) ∧
    E.Eligible s (E.Cell.column (iter s P c n).a) (T n) := by
  induction n with
  | zero =>
    refine ⟨w.cells.left,?_⟩
    obtain ⟨q,hq⟩ := w.cells.source
    refine ⟨q,hq.allowed.1,hq.fixed,?_,hq.guard⟩
    intro i hi
    have small : i < 6 := Nat.lt_succ_of_le hi
    simpa only [E.Cell.column,iter,dite_eq_left small] using hq.hit ⟨i,small⟩
  | succ j ih =>
    obtain ⟨pos,ok⟩ := ih (Nat.le_of_succ_le hn)
    let u := iter s P c j
    have old : (E.Cell.pos u.p u.a).Valid (gamma s a H+1) (T j 0) :=
      ⟨pos.spare,pos.gap,pos.inc,pos.last⟩
    have e := w.chain.edges j hn
    have tt := Nat.le_of_lt (e.src.lt (Nat.zero_le _))
    have move : act s P (T j 0) = T (j+1) 0 := congrFun (w.chain.move j hn) 0
    have next := old.move tt (Nat.le_of_eq move) (e.dst.lt (Nat.zero_le _))
    change (E.Cell.pos (act s P u.p) (fun i => act s P (u.a i))).Valid
      (gamma s a H+1) (T (j+1) 0) at next
    refine ⟨⟨next.1,next.2.1,next.2.2.1,next.2.2.2⟩,?_⟩
    have bind := ok.move (Nat.le_of_lt ((pos.within e.src).2 0)) P
    rw [w.chain.move j hn] at bind
    obtain ⟨q,hq⟩ := bind
    refine ⟨q,hq.small,hq.fix,?_,hq.guard⟩
    intro i hi
    have small : i < 6 := Nat.lt_succ_of_le hi
    simpa only [E.Cell.column,iter,D.Cell.map,image,dite_eq_left small] using hq.agree i hi

/-- The record's cell at stage n lies strictly below the next cutoff. -/
theorem strict (hn : n+1 ≤ len) :
    (iter s P c n).below (iter s P c (n+1)) := by
  induction n with
  | zero =>
    change c.below (D.Cell.map s P c)
    rw [w.cells.transport]
    exact w.cells.strict
  | succ j ih =>
    have h := (at_column w (Nat.le_of_succ_le hn)).1
    have small := (h.within (w.chain.usable (j+1) (Nat.le_of_succ_le hn)).dst).2 5
    exact act_strict (s := s) (a := P) small (ih (Nat.le_of_succ_le hn))

/-- The graph keeping its input unchanged lands in the next segment. -/
theorem inclusion (hn : n+1 ≤ len) {x : E.Cell}
    (h : x.Below (.pos (iter s P c n).p (iter s P c n).a)) :
    x.Below (.pos (iter s P c (n+1)).p (iter s P c (n+1)).a) := by
  cases x with
  | bot => trivial
  | pos p f =>
    have left := (at_column w (Nat.le_of_succ_le hn)).1
    exact Nat.lt_trans h (Nat.lt_trans left.gap (Nat.lt_trans
      (left.inc 0 5 (by decide)) (strict w hn)))

theorem domain (hn : n ≤ len) :
    E.Domain s H (gamma s a) P (suffix T n) .bot (iter s P c n).p (iter s P c n).a := by
  obtain ⟨b,h⟩ := at_column w hn
  exact ⟨True.intro,⟨b.spare,b.gap,b.inc,b.last⟩,True.intro,True.intro,h⟩

/-- The selected index determines the old cell. One fixed record in
the next cell segment serves every query. The same visit works for
the whole image, including different labels on the same cell. -/
theorem selected (m : Nat) (fit : m+2+320 ≤ len) :
    let lower := iter s P c (m+2)
    let upper := iter s P c (m+3)
    let B := gamma s a
    ∃ z : E.Binary E.GraphData,
      z.cell = E.Cell.column lower.a ∧
      z.src = E.graphOrigin (suffix T (m+2)) P .bot lower.p lower.a ∧
      (E.Cell.pos lower.p lower.a).Below (.pos upper.p upper.a) ∧
      (∀ k, m+2+162 ≤ k → k ≤ len →
        (UnitRecord.truth s (B H+1)).full (B := B) (H := H)
          id (fun _ _ => True) z (T k)) ∧
      ∀ k, m+2+162 ≤ k → k+158 ≤ len →
        (∃ v A C S, E.Visit s H 5 144 B z.src (T (k+147)) v A C S) ∧
        ∀ (Y : Type) (cell : Y → E.Cell) (y : Y),
          ((UnitRecord.truth s (B H+1)).member (B := B) (H := H)
            id z .bot (cell y) (T (k+147)) ↔
            ∃ x, (cell x).Below (.pos lower.p lower.a) ∧ x = y) := by
  intro lower upper B
  have hn : m+2 ≤ len := by omega
  obtain ⟨z,zc,zs,qual,ans⟩ := UnitRecord.common_visit
    (tail w hn) w.height (by omega) (domain w hn)
  refine ⟨z,zc,zs,strict w (n := m+2) (by omega),?_,?_⟩
  · intro k hk kl
    have h := qual (k-(m+2)) (by omega) (by omega)
    rw [suffix, show m+2+(k-(m+2)) = k by omega] at h
    exact h
  · intro k hk kl
    have h := ans (k-(m+2)) (by omega) (by omega)
    simp only [suffix, show m+2+(k-(m+2)+147) = k+147 by omega] at h
    refine ⟨h.1,?_⟩
    intro Y cell y
    apply (h.2 .bot (cell y)).trans
    constructor
    · exact fun e => ⟨y,e.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨rfl,hx⟩

#check selected
#print axioms selected
#check domain
#print axioms domain
#print axioms strict
#print axioms inclusion
end LTF.G.UnitIterate
