import LTF.I.ReferenceSpecial
import LTF.I.ReferenceGood
import LTF.I.ReferenceContext

/-! Replaying the actual compiled scan on a suffix, including nonstandard
distances. A bad row separates the initial tape from the empty tape in a
bounded closure table. Conversely every successful pop consumes a real
cell until the tape is empty. -/
namespace LTF.I.References
open LTF.A.Model LTF.B LTF.B.HeadCheck
open B.Raw.TapeAux (both eqT good pop)
variable {M : Type} [Ops M] {x y z d q a p i : M} {f g k : Raw.A}

private theorem putComp (hg : Runs g x y) (hf : Runs f y z) :
    Runs (f.comp g) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
  exact ⟨y,hg,hf⟩

private theorem putTl (h : Runs f x (pair y z)) : Runs f.tl x z :=
  buildTl h (.inr ⟨y,rfl⟩)

private theorem putYes {l : Raw.A} (hf : Runs f x y) (hg : Runs g x y)
    (hk : Runs k x z) : Runs (.ite f g k l) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.branch,sat_ex,sat_and,satGraph,satUnion,sat,
    val_lift,val]
  exact ⟨_,hf,_,hg,.inl ⟨rfl,hk⟩⟩

private theorem putNo {l : Raw.A} {w : M} (hf : Runs f x y) (hg : Runs g x w)
    (hn : y ≠ w) (hl : Runs l x z) : Runs (.ite f g k l) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.branch,sat_ex,sat_and,satGraph,satUnion,sat,
    val_lift,val]
  exact ⟨_,hf,_,hg,.inr ⟨hn,hl⟩⟩

private theorem putTest (hf : Runs f x y) (hg : Runs g x y) :
    Runs (eqT f g) x (num 1) := putYes hf hg rfl

private theorem putBoth (hf : Runs f x (num 1)) (hg : Runs g x (num 1)) :
    Runs (both f g) x (num 1) := putYes hf rfl hg

private theorem wit {n : Nat} (ρ : Fin n → M) (u v : Laver.Arith.Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

variable [IsPA M]

private theorem putIter (hf : Runs f x d) (hg : Runs g x i)
    (cl : ∀ s : M, mark s (num 0) d →
      (∀ j, (∃ t, i = add j t) → ∀ u v, mark s j u → Runs k u v → mark s (S j) v) →
      mark s i y) : Runs (.iter k f g) x y := by
  unfold Runs Raw.A.iter
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.recGraph,Raw.closed,Raw.rule,Raw.advance,Raw.mark,
    Raw.stepArg,satBit,wit,sat_and,sat_ex,sat,satGraph,valNext,valPair,val_lift,val]
  refine ⟨_,hf,_,hg,?_⟩
  intro s h
  apply cl s h.1
  intro j hj u v hu hv
  exact h.2 j hj u v hu (putComp (g := Raw.A.id.tl.tl)
    (putTl (putTl (show Runs .id (pair x (pair j u)) (pair x (pair j u)) from rfl))) hv)

def Good (u : M) := Runs (good Raw.wf (Raw.ax embedding)) u (num 1)

def Clean (d : M) := ∀ i u, Drops d i u → u ≠ num 0 → Good u

omit [IsPA M] in
private theorem popStep {u v : M} (h : Runs (pop Raw.wf (Raw.ax embedding)) u v) :
    v = u ∨ Good u ∧ ∃ l, u = pair l v := by
  obtain ⟨r,t,hr,ht,⟨e,hv⟩|⟨_,hv⟩⟩ := runIf h
  · obtain ⟨w,hw,⟨h₀,h₁⟩|⟨l,hl⟩⟩ := runTl hv
    · exact .inl (h₁.trans (h₀.symm.trans (runId hw)))
    · rw [e,runLit ht] at hr
      exact .inr ⟨hr,l,(runId hw).symm.trans hl⟩
  · exact .inl (runId hv)

private theorem protect {b u v : M} (bad : ¬Good b)
    (h : ∃ j, Drops u j b) (hv : Runs (pop Raw.wf (Raw.ax embedding)) u v) :
    le v u ∧ ∃ j, Drops v j b := by
  rcases popStep hv with rfl|⟨hu,l,rfl⟩
  · exact ⟨le_refl _,h⟩
  obtain ⟨j,hj⟩ := h
  rcases zero_or_succ j with rfl|⟨k,rfl⟩
  · exact (bad ((drops_zero.mp hj).symm ▸ hu)).elim
  · exact ⟨.inl (snd_lt_pair _ _),k,drops_cons_iff.mp hj⟩

private theorem noSkip
    (h : Runs (.iter (pop Raw.wf (Raw.ax embedding)) Raw.A.id.hd Raw.A.id.hd)
      (pair d q) (num 0)) : Clean d := by
  intro j b hb hn
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,hu,k,hk,cl⟩ := runPrim h
  rw [fstOf hu,fstOf hk] at cl
  have db : Definable (fun t => ∃ i, Drops t i b) := by
    refine ⟨[b],fun ρ cover => ?_⟩
    obtain ⟨m,hm⟩ := cover b (by simp)
    refine ⟨.ex (A.Outer.suffix (.var 1) (.var 0) (.var (m.succ.succ))),fun e => ?_⟩
    simp only [sat_ex,sat_suffix,val]
    change (∃ i, Drops (e 0) i (ρ m)) ↔ _
    rw [hm]
  have dp : Definable (fun a => ∃ i t, a = pair i t ∧ lt t (S d) ∧ ∃ k, Drops t k b) := by
    unfold pair S
    definable
  obtain ⟨s,put,get⟩ := table dp (pair (S (S d)) (S d))
  have read (i t : M) (ht : mark s i t) : lt t (S d) ∧ ∃ k, Drops t k b := by
    obtain ⟨r,w,e,h₁,h₂⟩ := get _ ht
    rw [(pair_inj e).2]
    exact ⟨h₁,h₂⟩
  have write (i t : M) (hi : lt i (S (S d))) (ht : lt t (S d)) (hb : ∃ k, Drops t k b) :
      mark s i t := put _ (pair_lt_pair hi ht) ⟨i,t,rfl,ht,hb⟩
  have stop : mark s d (num 0) := by
    refine cl s ⟨write _ _ (zero_lt_succ _) (lt_succ_self _) ⟨j,hb⟩,?_⟩
    rintro i ⟨m,hm⟩ t v ht hv
    obtain ⟨w,hw,hv⟩ := runComp hv
    have ew : w = t := tlOf (fun _ hh => sndOf hh) hw
    rw [ew] at hv
    obtain ⟨ltT,hT⟩ := read _ _ ht
    obtain ⟨leV,hV⟩ := protect bad hT hv
    refine write _ _ (succ_lt_succ ?_) (lt_of_le_of_lt leV ltT) hV
    rw [hm]
    exact lt_succ.mpr (le_add_right _ _)
  obtain ⟨_,h₀⟩ := (read _ _ stop).2
  exact hn (le_antisymm (lt_succ.mp h₀.2.1) (zero_le _))

theorem scanOut (h : Direct d q) : Clean d ∧ Runs Raw.A.id.hd.child d q := by
  unfold Direct Raw.verify Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨_,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  obtain ⟨hs,hq⟩ := runBoth ok
  obtain ⟨w,hw,hw₀⟩ := runEq hs
  rw [runLit hw₀] at hw
  obtain ⟨r,hr,hrq⟩ := runEq hq
  rw [sndOf hrq] at hr
  refine ⟨noSkip hw,?_⟩
  obtain ⟨t,ht,proj⟩ := runHd hr
  obtain ⟨l,hl,tl⟩ := runTl ht
  obtain ⟨a,ha,hd⟩ := runHd hl
  rw [fstOf ha] at hd
  exact buildHd (buildTl (buildHd (show Runs .id d d from rfl) hd) tl) proj

private theorem popEmpty : Runs (pop Raw.wf (Raw.ax embedding)) (num 0 : M) (num 0) :=
  (satGraph Fin.elim0 _ (.num 0) (.num 0)).mp
    (sound ((pop Raw.wf (Raw.ax embedding)).ground (Raw.TapeAux.pop_zero _ _)) _)

omit [IsPA M] in
private theorem popCell {u v : M} (h : Good (pair u v)) :
    Runs (pop Raw.wf (Raw.ax embedding)) (pair u v) v :=
  putYes h rfl (putTl (show Runs .id (pair u v) (pair u v) from rfl))

private theorem cell (hn : d ≠ num 0) (h : Good d) : ∃ u v, d = pair u v := by
  unfold Good good at h
  obtain ⟨l,hl,_⟩ := runEq (runBoth h).1
  obtain ⟨w,hw,⟨he,_⟩|⟨v,he⟩⟩ := runHd hl
  · exact (hn ((runId hw).symm.trans he)).elim
  · exact ⟨l,v,(runId hw).symm.trans he⟩

private theorem advance {s : M} (h : Clean d)
    (seed : mark s (num 0) d)
    (step : ∀ j, (∃ t, d = add j t) → ∀ u v, mark s j u →
      Runs (pop Raw.wf (Raw.ax embedding)) u v → mark s (S j) v) :
    mark s d (num 0) := by
  let P := fun j => le j d → ∃ u, mark s j u ∧ (u = num 0 ∨ Drops d j u)
  have dd := drops_def d
  have dp : Definable P := by
    unfold P le mark bit pair S
    definable
  have reach : P d := by
    apply induction_on d dp
    · exact fun _ => ⟨d,seed,.inr (drops_start _)⟩
    intro j ih hj
    have hj' := lt_of_lt_of_le (lt_succ_self j) hj
    obtain ⟨t,ht⟩ := lt_iff_add.mp hj'
    obtain ⟨u,hu,old⟩ := ih (.inl hj')
    have go := step j ⟨S t,ht⟩ u
    by_cases hz : u = num 0
    · subst u
      exact ⟨_,go _ hu popEmpty,.inl rfl⟩
    have du := old.resolve_left hz
    have gu := h _ _ du hz
    obtain ⟨l,v,rfl⟩ := cell hz gu
    have leu := lt_succ.mp du.2.1
    exact ⟨v,go _ hu (popCell gu),.inr (drops_step hj'
      (lt_of_lt_of_le (fst_lt_pair l v) leu) (lt_of_lt_of_le (snd_lt_pair l v) leu) leu du)⟩
  obtain ⟨u,hu,hz|hd⟩ := reach (le_refl _)
  · exact hz ▸ hu
  rcases zero_or_succ u with rfl|⟨v,rfl⟩
  · exact hu
  · exact (not_lt_of_le (drops_budget hd) (lt_of_add_pos _ _)).elim

theorem scanIn (hn : d ≠ num 0) (h : Clean d) (hq : Runs Raw.A.id.hd.child d q) :
    Direct d q := by
  have fst : Runs Raw.A.id.hd (pair d q) d :=
    buildHd (show Runs .id (pair d q) (pair d q) from rfl) (.inr ⟨q,rfl⟩)
  have snd : Runs Raw.A.id.tl (pair d q) q :=
    putTl (show Runs .id (pair d q) (pair d q) from rfl)
  have out : Runs Raw.A.id.hd.hd.child (pair d q) q := by
    obtain ⟨t,ht,proj⟩ := runHd hq
    obtain ⟨l,hl,tl⟩ := runTl ht
    obtain ⟨u,hu,hd⟩ := runHd hl
    rw [runId hu] at hd
    exact buildHd (buildTl (buildHd fst hd) tl) proj
  have walk : Runs (.iter (pop Raw.wf (Raw.ax embedding)) Raw.A.id.hd Raw.A.id.hd)
      (pair d q) (num 0) :=
    putIter fst fst (fun _ => advance h)
  unfold Direct Raw.verify Raw.raw
  exact putNo fst rfl hn (putBoth (putTest walk rfl) (putTest out snd))

omit [IsPA M] in
theorem directChecked (h : Direct d q) : Checked d q := by
  unfold Checked B.prfTE
  rw [prfAt,satUnion]
  left
  rw [satGraph,valPair]
  exact h

theorem recheck (h : Clean d) (hd : Drops d i x) (hn : x ≠ num 0)
    (hq : Runs Raw.A.id.hd.child x q) : Checked x q :=
  directChecked (scanIn hn (fun _ _ hu => h _ _ (chainDrops hd hu)) hq)

end LTF.I.References
