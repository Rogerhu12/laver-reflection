import LTF.TOP3.Schedule

/-! T3-R. Read a bounded counter-row of a direct proof as an ordinary
external origin and formula. The bound fixes a finite set of *pairs of
codes*. The model-dependent sign test remains explicit. Positions in
the original proof need not be standard. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.TOP3.Retape
open LTF.B.Internal LTF.B.Internal.Replay
variable {M : Type} [Ops M] [IsPA M] {b a d w q : M}

private theorem initial {x : M} {k : Nat} (h : lt x (num k)) :
    ∃ i : Fin k, x = num i.val := by
  induction k with
  | zero => exact (not_lt_zero _ h).elim
  | succ k ih =>
    rw [numeral] at h
    rcases lt_succ.mp h with g|e
    · obtain ⟨i,ei⟩ := ih g
      exact ⟨⟨i.val,Nat.lt.step i.isLt⟩,ei⟩
    · exact ⟨⟨k,Nat.lt_succ_self _⟩,e⟩

private theorem rowBound {c o k : M} (h : lt (row c (one 0 o) (num 0)) k) :
    lt c k ∧ lt o k := by
  have co := lt_trans (snd_lt_pair ..) (lt_trans (fst_lt_pair ..) h)
  have rule := lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) co)
  exact ⟨lt_trans (fst_lt_pair ..) co,
    lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) rule)⟩

private theorem recorded {i c o v : M} (h : Direct d q)
    (line : Drops d i (row c (one 0 o) v)) :
    Runs (B.Raw.ax B.embedding) (pair o c) (num 1) := by
  have suffix : Direct (row c (one 0 o) v) c := by
    apply scanIn (nonzero _ _) (fun _ _ g => (scanOut h).1 _ _ (chainDrops line g))
    have base : Runs B.Raw.A.id (row c (one 0 o) v)
        (pair (lineEntry c (one 0 o)) v) := rfl
    exact hdRuns (tlRuns (hdRuns base))
  exact (LD.scanAxiom (wf := B.Raw.wf) (ax := B.Raw.ax B.embedding)
    (q := c) (o := o) (p := v) (c := c) suffix).2

private theorem external {c o : Nat}
    (run : Runs (B.Raw.ax B.embedding) (pair (num o : M) (num c)) (num 1)) :
    ∃ u : B.Origin, ∃ p : B.Fm, o = u.code ∧ c = p.code ∧ u.read B.TE = some p := by
  let f := B.Raw.ax B.embedding
  have ref : Runs f (num (B.cons o c) : M) (num (f.run (B.cons o c))) :=
    (satGraph Fin.elim0 f (.num (B.cons o c)) (.num (f.run (B.cons o c)))).mp
      (sound (f.ground (x := B.cons o c) (y := f.run (B.cons o c)) rfl) _)
  rw [numCons] at ref
  exact (B.Raw.ax_iff B.embedding o c).mp (num_inj.mp (runsUnique ref run))

private theorem singletonCode (u : B.Origin) (p : B.Fm) :
    (num (B.tapeCode (B.single u p)) : M) =
      row (num p.code) (one 0 (num u.code)) (num 0) := by
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.node,B.encList,id_eq,numCons]
  <;> rfl

def forbidden (M : Type) [Ops M] {k : Nat} (c o : Fin k) : Prop :=
  Minor (num o.val : M) ∧
    lt (row (num c.val) (one 0 (num o.val)) (num 0) : M) (num k) ∧
    (∃ u : B.Origin, ∃ p : B.Fm,
      o.val = u.code ∧ c.val = p.code ∧ u.read B.TE = some p) ∧
    ¬ H6.Pieces.Good (num c.val : M)

def occurs {k : Nat} (d : M) (c o : Fin k) : Prop :=
  ∃ i v, Drops d i (row (num c.val) (one 0 (num o.val)) v)

theorem smaller_iff (k : Nat) (h : Direct d q) :
    Smaller d (num k) ↔ ∃ c o : Fin k, forbidden M c o ∧ occurs d c o := by
  constructor
  · rintro ⟨i,c,o,v,hit,tag,less,_,bad⟩
    obtain ⟨x,rfl⟩ := initial (rowBound less).1
    obtain ⟨y,rfl⟩ := initial (rowBound less).2
    exact ⟨x,y,⟨tag,less,external (recorded h hit),bad⟩,i,v,hit⟩
  · rintro ⟨c,o,⟨tag,less,⟨u,p,ho,hc,pass⟩,bad⟩,i,v,hit⟩
    refine ⟨i,_,_,v,hit,tag,less,?_,bad⟩
    rw [ho,hc,← singletonCode]
    exact tapeOk (B.single_correct pass)

def cap := B.tapeCode (tail 0)

theorem atZero_iff (fail : sat (args b a d) I.datum.fails)
    (src : Source b a q) (h : Direct d q) (width : Tight d w) :
    selectedZero (args b a (extendTape d w)) ↔
      ¬ ∃ c o : Fin cap, forbidden M c o ∧ occurs d c o := by
  have sz : zrow M = num cap := (numeralSingle 0 (ground 0)).symm
  rw [(failureAtZero fail src h width).2,sz,smaller_iff cap h]

#print axioms smaller_iff
#print axioms atZero_iff
end LTF.TOP3.High
