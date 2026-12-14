import LTF.TOP3.Leaf
import LTF.I.ReferenceSegment

/-! T3-R. Reading a positive reference after the older part of a
clean tape is extended. Both indices and tape lengths may be nonstandard.
The proof uses the same iteration graph and the actual bit cut. -/
namespace LTF.TOP3.Retape
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.I.References
open Raw.TapeAux (good both eqT either)
variable {M : Type} [Ops M] {f g k b : Raw.A} {x y z u v d i p s : M}

theorem pairRuns (hf : Runs f x y) (hg : Runs g x z) :
    Runs (.pair f g) x (pair y z) := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat,
    valPair, val_lift, val]
  exact ⟨y,hf,z,hg,rfl⟩

theorem compRuns (hg : Runs g x y) (hf : Runs f y z) :
    Runs (f.comp g) x z := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
  exact ⟨y,hg,hf⟩

theorem ifRuns (hf : Runs f x y) (hg : Runs g x z)
    (a : (y = z ∧ Runs k x u) ∨ (y ≠ z ∧ Runs b x u)) :
    Runs (.ite f g k b) x u := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.branch,sat_ex,sat_and,satGraph,satUnion,sat,
    val_lift,val]
  exact ⟨_,hf,_,hg,a⟩

theorem tlRuns (h : Runs f x (pair y z)) : Runs f.tl x z :=
  buildTl h (.inr ⟨y,rfl⟩)

theorem hdRuns (h : Runs f x (pair y z)) : Runs f.hd x y :=
  buildHd h (.inr ⟨z,rfl⟩)

theorem conjoin (a : Runs f x (num 1)) (b : Runs g x (num 1)) :
    Runs (both f g) x (num 1) :=
  ifRuns a rfl (.inl ⟨rfl,b⟩)

theorem eqRuns (a : Runs f x y) (b : Runs g x y) : Runs (eqT f g) x (num 1) :=
  ifRuns a b (.inl ⟨rfl,rfl⟩)

/-- Program fragments which are unchanged, including a negative
test. A successful equality involving a reference is handled below. -/
def Keep (x y : M) (f : Raw.A) := ∀ ⦃z⦄, Runs f x z → Runs f y z

theorem Keep.lit (i : Nat) : Keep x y (.lit i) := fun _ h => h

theorem Keep.hd (a : Keep x y f) : Keep x y f.hd := by
  intro z h
  obtain ⟨_,t,p⟩ := runHd h
  exact buildHd (a t) p

theorem Keep.tl (a : Keep x y f) : Keep x y f.tl := by
  intro z h
  obtain ⟨_,t,p⟩ := runTl h
  exact buildTl (a t) p

theorem Keep.child (a : Keep x y f) : Keep x y f.child := a.tl.hd

theorem Keep.pair (a : Keep x y f) (b : Keep x y g) : Keep x y (.pair f g) := by
  intro z h
  obtain ⟨_,_,t,u,rfl⟩ := runPair h
  exact pairRuns (a t) (b u)

theorem Keep.comp (a : Keep x y g) (f : Raw.A) : Keep x y (f.comp g) := by
  intro z h
  obtain ⟨_,t,u⟩ := runComp h
  exact compRuns (a t) u

theorem Keep.branch {l : Raw.A} (a : Keep x y f) (b : Keep x y g)
    (c : Keep x y k) (d : Keep x y l) : Keep x y (.ite f g k l) := by
  intro z h
  obtain ⟨_,_,t,u,ab⟩ := runIf h
  refine ifRuns (a t) (b u) ?_
  rcases ab with ⟨e,h⟩|⟨e,h⟩
  · exact .inl ⟨e,c h⟩
  · exact .inr ⟨e,d h⟩

theorem Keep.test (a : Keep x y f) (b : Keep x y g) : Keep x y (eqT f g) :=
  a.branch b (.lit 1) (.lit 0)

theorem Keep.both (a : Keep x y f) (b : Keep x y g) : Keep x y (Raw.TapeAux.both f g) :=
  a.branch (.lit 1) b (.lit 0)

theorem Keep.tag₁ (a : Keep x y f) (i : Nat) : Keep x y (.tag i [f]) :=
  (Keep.lit i).pair (a.pair (.lit 0))

theorem Keep.tag₂ (a : Keep x y f) (b : Keep x y g) (i : Nat) :
    Keep x y (.tag i [f,g]) :=
  (Keep.lit i).pair (a.pair (b.pair (.lit 0)))

theorem Keep.tag₃ (a : Keep x y f) (b : Keep x y g) (c : Keep x y k) (i : Nat) :
    Keep x y (.tag i [f,g,k]) :=
  (Keep.lit i).pair (a.pair (b.pair (c.pair (.lit 0))))

variable [IsPA M]

theorem headKept (z p s : M) : Keep (pair z p) (pair z s) Raw.A.id.hd := by
  intro u h
  rw [fstOf h]
  exact hdRuns (show Runs .id (pair z s) (pair z s) from rfl)

theorem cell (hn : d ≠ num 0) (h : Good d) : ∃ u v, d = pair u v := by
  unfold Good good at h
  obtain ⟨l,hl,_⟩ := runEq (runBoth h).1
  obtain ⟨w,hw,⟨he,_⟩|⟨v,he⟩⟩ := runHd hl
  · exact (hn ((runId hw).symm.trans he)).elim
  · exact ⟨l,v,(runId hw).symm.trans he⟩

private def Reach (p i y : M) :=
  ∀ s : M, mark s (num 0) p →
    (∀ j, lt j i → mark s j (num 0) → mark s (S j) (num 0)) →
    (∀ j, lt j i → ∀ a b, mark s j (pair a b) → mark s (S j) b) →
    mark s i y

private theorem Reach.base (p : M) : Reach p (num 0) p := fun _ h _ _ => h

private theorem Reach.pop (h : Reach p i (pair x y)) : Reach p (S i) y :=
  fun s a b c => c i (lt_succ_self _) x y
    (h s a (fun j l => b j (lt_trans l (lt_succ_self _)))
      (fun j l => c j (lt_trans l (lt_succ_self _))))

private theorem Reach.zero (h : Reach p i (num 0)) : Reach p (S i) (num 0) :=
  fun s a b c => b i (lt_succ_self _)
    (h s a (fun j l => b j (lt_trans l (lt_succ_self _)))
      (fun j l => c j (lt_trans l (lt_succ_self _))))

private theorem reachDef (p : M) : Definable₂ (Reach p) := by
  have hb : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable₂ Reach mark pair S
  definable

private theorem simultaneous (clean : Clean p) (c : Cut s p) (i : M) :
    Reach p i (num 0) ∨ ∃ z t u,
      Reach p i (pair z t) ∧ Reach s i (pair z u) := by
  let P := fun j => Reach p j (num 0) ∨
    ∃ x y, Reach p j x ∧ Reach s j y ∧ Drops p j x ∧ Cut y x
  have dd := drops_def p
  have dh := reachDef p
  have dg := reachDef s
  have dp : Definable P := by
    unfold P Cut Span joinTape
    definable
  have go : P i := by
    apply induction_on i dp
    · exact .inr ⟨p,s,.base _,.base _,drops_start _,c⟩
    intro j ih
    rcases ih with h | ⟨x,y,h,g,e,cut⟩
    · exact .inl h.zero
    by_cases empty : x = num 0
    · subst x
      exact .inl h.zero
    obtain ⟨z,t,rfl⟩ := cell empty (clean j x e empty)
    obtain ⟨u,rfl,tail⟩ := cut.peel
    have drop := chainDrops e (drops_next z (drops_start t))
    rw [add_succ,add_zero] at drop
    exact .inr ⟨t,u,h.pop,g.pop,drop,tail⟩
  rcases go with h | ⟨x,y,h,g,e,cut⟩
  · exact .inl h
  by_cases empty : x = num 0
  · exact .inl (empty ▸ h)
  obtain ⟨z,t,rfl⟩ := cell empty (clean i x e empty)
  obtain ⟨u,rfl,_⟩ := cut.peel
  exact .inr ⟨z,t,u,h,g⟩

private theorem witness {n : Nat} (ρ : Fin n → M) (u v : Laver.Arith.Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

private theorem Reach.iter (h : Reach p i y) (hf : Runs f x p) (hg : Runs g x i) :
    Runs (.iter Raw.A.id.tl f g) x y := by
  unfold Runs Raw.A.iter
  rw [Raw.A.graph]
  simp only [Raw.bindTwo,Raw.bindOne,Raw.recGraph,Raw.closed,Raw.rule,Raw.advance,Raw.mark,
    Raw.stepArg,satBit,witness,sat_and,sat_ex,sat,satGraph,valNext,valPair,val_lift,val]
  refine ⟨_,hf,_,hg,?_⟩
  intro a closed
  have step (j : M) (hj : lt j i) (u v : M) (hu : mark a j u)
      (hv : Runs Raw.A.id.tl u v) : mark a (S j) v := by
    obtain ⟨l,hl⟩ := lt_iff_add.mp hj
    exact closed.2 j ⟨S l,hl⟩ u v hu (compRuns (g := Raw.A.id.tl.tl)
      (tlRuns (tlRuns (show Runs .id (pair x (pair j u)) (pair x (pair j u)) from rfl))) hv)
  exact h a closed.1
    (fun j hj hu => step j hj _ _ hu (buildTl (show Runs .id (num 0 : M) (num 0) from rfl)
      (.inl ⟨rfl,rfl⟩)))
    (fun j hj z t hu => step j hj _ _ hu
      (tlRuns (show Runs .id (pair z t) (pair z t) from rfl)))

theorem read (c : Cut s p) (clean : Clean p) (keep : Keep (pair z p) (pair z s) f)
    (ne : u ≠ num 0)
    (h : Runs (Raw.A.atPos Raw.A.id.tl f).child (pair z p) u) :
    Runs (Raw.A.atPos Raw.A.id.tl f).child (pair z s) u := by
  obtain ⟨w,hw,ew⟩ := runHd h
  obtain ⟨a,ha,ea⟩ := runTl hw
  obtain ⟨v,hv,ev⟩ := runHd ha
  obtain ⟨_,_,i,hi,_⟩ := runPrim hv
  have old := tlRuns (show Runs .id (pair z p) (pair z p) from rfl)
  have fresh := tlRuns (show Runs .id (pair z s) (pair z s) from rfl)
  rcases simultaneous clean c i with empty|⟨l,t,b,h₁,h₂⟩
  · have hz := runsUnique hv (empty.iter old hi)
    subst v
    have ha0 := ev.resolve_right (by rintro ⟨_,e⟩; exact nonzero _ _ e.symm)
    rw [ha0.2] at ea
    have hw0 := ea.resolve_right (by rintro ⟨_,e⟩; exact nonzero _ _ e.symm)
    rw [hw0.2] at ew
    have hu0 := ew.resolve_right (by rintro ⟨_,e⟩; exact nonzero _ _ e.symm)
    exact (ne hu0.2).elim
  · have hz := runsUnique hv (h₁.iter old hi)
    rw [hz] at ev
    have eq : a = l := fstOf
      (buildHd (show Runs .id (pair l t) (pair l t) from rfl) ev)
    subst a
    exact buildHd (buildTl (hdRuns (h₂.iter fresh (keep hi))) ea) ew

end LTF.TOP3.Retape
