import LTF.L1.ZF
import LTF.LA2.Checker
import LTF.A.ArithmeticNum

/-! Invert the first transition of the row verifier, retaining both
the annotation and the claimed output. All program runs in this file
are relations on the ambient model, including the scan counter. -/
namespace LTF.LA2.Scan
open Laver.Arith (Form Proof Term)
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Raw.TapeAux (both either eqT good pop)
open LTF.B.Internal (pairT nodeT)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]
variable {q p o i b : M}

private def lineTest := B.Raw.A.id.hd
private def rule := lineTest.tl.child

private theorem lineValue {x : M} (h : Runs lineTest (row q (one 0 o) p) x) :
    x = pair (num 0) (pair q (pair (one 0 o) (num 0))) := fstOf h

private theorem ruleValue {x : M} (h : Runs rule (row q (one 0 o) p) x) :
    x = one 0 o := by
  have rest : ∀ u, Runs lineTest.tl (row q (one 0 o) p) u →
      u = pair q (pair (one 0 o) (num 0)) :=
    fun _ g => tlOf (fun _ hh => lineValue hh) g
  exact hdOf (a := lineTest.tl.tl) (q := num 0) (fun _ g => tlOf rest g) h

private theorem originValue {x : M} (h : Runs rule.child (row q (one 0 o) p) x) :
    x = o := by
  have read : ∀ u, Runs rule (row q (one 0 o) p) u →
      u = pair (num 0) (pair o (num 0)) := fun _ g => ruleValue g
  exact hdOf (a := rule.tl) (q := num 0) (fun _ g => tlOf read g) h

private theorem conclusion {x : M} (h : Runs lineTest.child (row q (one 0 o) p) x) :
    x = q :=
  hdOf (a := lineTest.tl) (q := pair (one 0 o) (num 0))
    (fun _ g => tlOf (fun _ hh => lineValue hh) g) h

omit [IsPA M] in
private theorem tag {n : Nat} {xs : List B.Raw.A} {x y : M}
    (h : Runs (.tag n xs) x y) : ∃ v, y = pair (num n) v := by
  obtain ⟨u,v,hu,_,e⟩ := runPair h
  exact ⟨v,by rw [e,runLit hu]⟩

private theorem wrong {n : Nat} {xs : List B.Raw.A} {f : B.Raw.A}
    (hn : n ≠ 0)
    (h : Runs (both (eqT rule (.tag n xs)) f) (row q (one 0 o) p) (num 1)) :
    False := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨v,hv⟩ := tag ht
  exact hn (num_inj.mp (pair_inj (hv.symm.trans (ruleValue hu))).1)

private theorem axiomAt
    (h : Runs (good B.Raw.wf (B.Raw.ax B.embedding)) (row q (one 0 o) p) (num 1)) :
    Runs (B.Raw.ax B.embedding) (pair o q) (num 1) := by
  unfold good at h
  rcases runEither (runBoth (runBoth h).2).2 with ha|hi
  · obtain ⟨u,hu,hx⟩ := runComp (runBoth ha).2
    obtain ⟨x,y,g,k,e⟩ := runPair hu
    rw [e,originValue g,conclusion k] at hx
    exact hx
  rcases runEither hi with hm|hg
  · exact (wrong (n := 1) (by decide) hm).elim
  · exact (wrong (n := 2) (by decide) hg).elim

omit [IsPA M] in
private theorem splitAx {a b : B.Raw.A} {x : M}
    (h : Runs (B.Raw.LogicCheck.join a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

private theorem high {n : Nat} {f : B.Raw.A} {args : List B.Raw.A}
    (hn : 7 ≤ n) (hi : lt i (num 7))
    (h : Runs (B.Raw.LogicCheck.meet (B.Raw.LogicCheck.test B.Raw.A.id.hd (.tag n args)) f)
      (pair (pair i b) q) (num 1)) : False := by
  have h₁ := (runBoth (a := B.Raw.LogicCheck.test B.Raw.A.id.hd (.tag n args)) (b := f) h).1
  obtain ⟨u,hu,ht⟩ := runEq (a := B.Raw.A.id.hd) (b := .tag n args) h₁
  obtain ⟨v,hv⟩ := tag ht
  have e : i = num n := (pair_inj ((fstOf hu).symm.trans hv)).1
  rw [e] at hi
  exact Nat.not_lt.mpr hn (num_lt.mp hi)

private theorem logicalAt (hi : lt i (num 7))
    (h : Runs (B.Raw.ax B.embedding) (pair (pair i b) q) (num 1)) :
    Runs B.Raw.logical (pair (pair i b) q) (num 1) := by
  unfold B.Raw.ax at h
  rcases splitAx h with hl|rest
  · exact hl
  rcases splitAx rest with hz|hs
  · exact (high (n := 7) (by decide) hi hz).elim
  · exact (high (n := 8) (by decide) hi hs).elim

omit [IsPA M] in
private theorem stuck (wf ax : B.Raw.A) {d : M}
    (bad : ¬ Runs (good wf ax) d (num 1)) (w : M) (h : Runs (pop wf ax) d w) :
    w = d := by
  obtain ⟨u,v,hu,hv,⟨e,_⟩|⟨_,hw⟩⟩ := runIf h
  · exact (bad ((e.trans (runLit hv)) ▸ hu)).elim
  · exact runId hw

private theorem output {c u : M}
    (h : Runs B.Raw.A.id.hd.hd.child (pair (row q (one 0 o) p) c) u) :
    u = q := by
  let a := B.Raw.A.id.hd
  have l : ∀ t, Runs a.hd (pair (row q (one 0 o) p) c) t →
      t = pair (num 0) (pair q (pair (one 0 o) (num 0))) :=
    fun _ g => hdOf (q := p) (fun _ hh => fstOf hh) g
  exact hdOf (a := a.hd.tl) (q := pair (one 0 o) (num 0))
    (fun _ g => tlOf l g) h

theorem verify {c : M} (hi : lt i (num 7))
    (h : Runs (B.Raw.verify B.embedding) (pair (row q (one 0 (pair i b)) p) c) (num 1)) :
    c = q ∧ Runs B.Raw.logical (pair (pair i b) c) (num 1) := by
  change Runs (B.Raw.raw B.Raw.wf (B.Raw.ax B.embedding)) _ _ at h
  unfold B.Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨ne,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  obtain ⟨iter,read⟩ := runBoth ok
  obtain ⟨x,hx,hc⟩ := runEq read
  have eq := (sndOf hc).symm.trans (output hx)
  refine ⟨eq,?_⟩
  rw [eq]
  apply logicalAt hi
  apply axiomAt (p := p)
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,hz,zero⟩ := runEq iter
  have he := stationary hz (d := row q (one 0 (pair i b)) p)
    (fun _ g => fstOf g) (stuck _ _ bad)
  exact nonzero _ _ (he.symm.trans (runLit zero))

def origin : Form 9 :=
  .ex (.eq (.var 3) (pairT (nodeT 0 [.var 2,nodeT 0 [.var 1]]) (.var 0)))

def recognised : Form 8 :=
  .ex (.and origin (B.Raw.logical.graph (pairT (.var 0) (.var 1)) (.num 1)))

def logicalHead : Form 8 := I.Instruction.logical (.var 1)

theorem recover : Proof [L1.ZFStep.directLane,logicalHead] recognised := by
  apply I.consequence
  intro N inst pa ρ ctx
  have head : sat ρ logicalHead := ctx _ (.tail _ (.head _))
  simp only [logicalHead,I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat] at head
  obtain ⟨i,b,hi,q,p,ht⟩ := head
  change ρ 1 = row q (one 0 (pair i b)) p at ht
  have checked : sat ρ L1.ZFStep.directLane := ctx _ (.head _)
  rw [L1.ZFStep.directLane,satGraph,valPair] at checked
  change Runs _ (pair (ρ 1) (ρ 0)) (num 1) at checked
  rw [ht] at checked
  obtain ⟨hc,yes⟩ := verify hi checked
  rw [recognised,sat_ex]
  refine ⟨pair i b,(sat_and ..).mpr ⟨?_,(satGraph ..).mpr yes⟩⟩
  rw [origin,sat_ex]
  exact ⟨p,show ρ 1 = row (ρ 0) (one 0 (pair i b)) p from hc.symm ▸ ht⟩

theorem excludesSplice : Proof [logicalHead] (.neg L1.ZFStep.spliceLane) := by
  apply I.consequence
  intro N inst pa ρ ctx
  have head : sat ρ logicalHead := ctx _ (.head _)
  simp only [logicalHead,I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat] at head
  obtain ⟨i,b,_,q,p,ht⟩ := head
  exact L1.ZFStep.noSplice ρ q (pair i b) p ht

theorem directCases {c : M} (hi : lt i (num 7))
    (h : Runs (B.Raw.verify B.embedding) (pair (row q (one 0 (pair i b)) p) c) (num 1)) :
    c = q ∧ Checker.Cases (pair i b) c :=
  ⟨(verify hi h).1,Checker.splitLogical (verify hi h).2⟩

#print axioms directCases
#print axioms recover
#print axioms excludesSplice
end LTF.LA2.Scan
