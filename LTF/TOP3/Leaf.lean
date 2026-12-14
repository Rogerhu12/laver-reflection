import LTF.I.ReferenceScan
import LTF.LD.Direct

/-! T3-R. A checked origin carries the same output when the older tape
is cut away. In the direct case this replays the raw row test and scan
on the shorter input. The family case uses the actual certified shape. -/

namespace LTF.TOP3.Leaf
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
open LTF.I.References
open Raw.TapeAux (good both eqT)

variable {M : Type} [Ops M] {f g a b : Raw.A} {x y z : M}

private theorem together (hf : Runs f x y) (hg : Runs g x z) :
    Runs (.pair f g) x (pair y z) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat,
    valPair, val_lift, val]
  exact ⟨y,hf,z,hg,rfl⟩

private theorem compose (hg : Runs g x y) (hf : Runs f y z) :
    Runs (f.comp g) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
  exact ⟨y,hg,hf⟩

private theorem yes (hf : Runs f x y) (hg : Runs g x y)
    (ha : Runs a x z) : Runs (.ite f g a b) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.branch,sat_ex,sat_and,satGraph,satUnion,sat,
    val_lift,val]
  exact ⟨_,hf,_,hg,.inl ⟨rfl,ha⟩⟩

private theorem test (hf : Runs f x y) (hg : Runs g x y) :
    Runs (eqT f g) x (num 1) := yes hf hg rfl

private theorem andRun (hf : Runs f x (num 1)) (hg : Runs g x (num 1)) :
    Runs (both f g) x (num 1) := yes hf rfl hg

private theorem leftRun (hf : Runs f x (num 1)) :
    Runs (Raw.TapeAux.either f g) x (num 1) := yes hf rfl rfl

private theorem first (h : Runs f x (pair y z)) : Runs f.hd x y :=
  buildHd h (.inr ⟨z,rfl⟩)

private theorem rest (h : Runs f x (pair y z)) : Runs f.tl x z :=
  buildTl h (.inr ⟨y,rfl⟩)

variable [IsPA M] {c q p o d : M}

private theorem directRow (wf : Runs Raw.wf c (num 1))
    (ax : Runs (Raw.ax embedding) (pair o c) (num 1)) :
    Direct (row c (one 0 o) (num 0)) c := by
  let t := row c (one 0 o) (num 0)
  have line : Runs Raw.A.id.hd t (lineEntry c (one 0 o)) :=
    first (show Runs .id t (pair (lineEntry c (one 0 o)) (num 0)) from rfl)
  have out : Runs Raw.A.id.hd.child t c := first (rest line)
  have rule : Runs Raw.A.id.hd.tl.child t (one 0 o) :=
    first (rest (rest line))
  have origin : Runs Raw.A.id.hd.tl.child.child t o := first (rest rule)
  have zero : Runs (.lit 0) t (num 0) := rfl
  have pass : Good t := by
    unfold Good good
    apply andRun
    · exact test line (together zero (together out (together rule zero)))
    apply andRun (compose out wf)
    apply leftRun
    exact andRun (test rule (together zero (together origin zero)))
      (compose (together origin out) ax)
  refine scanIn (nonzero _ _) ?_ out
  intro i u du hu
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · rw [drops_zero.mp du]
    exact pass
  · have tail : Drops (num 0) j u := drops_cons_iff.mp du
    rcases lt_succ.mp tail.2.1 with bad|e
    · exact (not_lt_zero u bad).elim
    · exact (hu e).elim

private theorem shortenScan (ok : Direct d c) (e : d = row q (one 0 o) p) :
    q = c ∧ Checked (row c (one 0 o) (num 0)) c := by
  rw [e] at ok
  obtain ⟨eq,ax⟩ := LD.scanAxiom (wf := Raw.wf) (ax := Raw.ax embedding)
    (q := q) (o := o) (p := p) (c := c) ok
  subst q
  have h := (scanOut ok).1 _ _ (drops_start _) (nonzero _ _)
  unfold Good good at h
  obtain ⟨u,hu,wf⟩ := runComp (runBoth (runBoth h).2).1
  rw [outputField hu] at wf
  exact ⟨rfl,directChecked (directRow wf ax)⟩

private theorem rowEq {r s t : M} (e : row c r t = row q s p) :
    c = q ∧ r = s ∧ t = p := by
  have a := pair_inj e
  have b := pair_inj (pair_inj a.1).2
  exact ⟨b.1,(pair_inj b.2).1,a.2⟩

private theorem wrong {k : Nat} {i j u : M} (e : three k i j u = one 0 o) :
    k = 0 :=
  num_inj.mp (pair_inj e).1

/-- The single row has exactly the given output, even if the parameter,
conclusion and length of the original tape are all nonstandard. -/
theorem shorten (ok : Checked d c) (e : d = row q (one 0 o) p) :
    q = c ∧ Checked (row c (one 0 o) (num 0)) c := by
  rcases checkedFamily ok with direct | ⟨w,l,f⟩ | mixed
  · exact shortenScan direct e
  · cases f with
    | ground t b okT =>
      have ht := sound (Raw.scan_num ((Prf_code TE t b).trans (lift_check embedding okT)))
        (M := M) Fin.elim0
      rw [satGraph] at ht
      exact shortenScan ht e
    | ax q' o' =>
      obtain ⟨eq,tag,_⟩ := rowEq e
      rw [← tag]
      exact ⟨eq.symm,ok⟩
    | gen => have := wrong (rowEq e).2.1; contradiction
    | mp => have := wrong (rowEq e).2.1; contradiction
  · cases mixed with
    | splice => have := wrong (rowEq e).2.1; contradiction

#print axioms shorten
end LTF.TOP3.Leaf
