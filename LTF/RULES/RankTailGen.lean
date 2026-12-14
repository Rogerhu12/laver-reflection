import LTF.RULES.RankTailDef

/-! A binder is added only after its response certificates have been
collected in one strictly lower-degree support. The parent is excluded
from the exact body slice. No arbitrary force is silently reduced to
that lower degree, and no completion hypothesis is used in the construction. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {h b r i a e p s u v k : M}

theorem LocalForces.byPositive (hit : mark p a e) : LocalForces p s a e True :=
  fun _ table => iff_of_true ((table.1.self).1 hit) trivial

theorem LocalForces.byNegative (hit : mark s a e) : LocalForces p s a e False :=
  fun _ table => iff_of_false ((table.1.self).2 hit) id

theorem mergeClosed (left : Mask h b p s) (right : Mask h b u v)
    (lowLeft : RankPersistent.Closed r p s) (lowRight : RankPersistent.Closed r u v) :
    ∃ t w, Mask h b t w ∧ RankPersistent.Closed r t w ∧
      Free.Includes p s t w ∧ Free.Includes u v t w := by
  obtain ⟨q,z,joined,first,second⟩ := merge left right
  obtain ⟨t,positive⟩ := RankSlice.clip q r
  obtain ⟨w,negative⟩ := RankSlice.clip z r
  refine ⟨t,w,joined.clip positive negative,RankPersistent.closed positive negative,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro c f hit
    exact positive.keeps (lowLeft c f (.inl hit)) (first.1 c f hit)
  · intro c f hit
    exact negative.keeps (lowLeft c f (.inr hit)) (first.2 c f hit)
  · intro c f hit
    exact positive.keeps (lowRight c f (.inl hit)) (second.1 c f hit)
  · intro c f hit
    exact negative.keeps (lowRight c f (.inr hit)) (second.2 c f hit)

def LowerBatch (h b r i a e k : M) :=
  ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧
    ∀ x, lt x k → (lt x b ∨ chart selector i a e x) → names h x →
      ∃ f, Next e i x f ∧ LocalForces p s a f True

theorem lowerBatchDefined (h b r i a e : M) :
    Definable (LowerBatch h b r i a e) := by
  unfold Definable LowerBatch RankPersistent.Closed
  repeat' first
    | apply maskDef h
    | apply app₁ (RankSlice.familyDefined r)
    | apply localTrueDef
    | apply nextDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem collectLower (k : M)
    (good : ∀ x, names h x → ∀ f, Next e i x f →
      ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧ LocalForces p s a f True) :
    LowerBatch h b r i a e k := by
  apply induction_on k (lowerBatchDefined h b r i a e)
  · refine ⟨num 0,num 0,Mask.empty h b,?_,?_⟩
    · intro c f hit
      exact hit.elim (fun yes => (not_lt_zero _ (Names.bit_lt yes)).elim)
        (fun no => (not_lt_zero _ (Names.bit_lt no)).elim)
    · intro x low
      exact (not_lt_zero _ low).elim
  · intro x previous
    obtain ⟨p,s,source,closed,answers⟩ := previous
    by_cases needed : (lt x b ∨ chart selector i a e x) ∧ names h x
    · obtain ⟨f,next⟩ := Choice.nextExists e i x
      obtain ⟨u,v,other,low,forced⟩ := good x needed.2 f next
      obtain ⟨t,w,joined,closed',first,second⟩ := mergeClosed source other closed low
      refine ⟨t,w,joined,closed',?_⟩
      intro y small allowed domain
      rcases lt_succ.mp small with before | equal
      · obtain ⟨g,next',body⟩ := answers y before allowed domain
        exact ⟨g,next',body.mono first⟩
      · subst y
        exact ⟨f,next,forced.mono second⟩
    · refine ⟨p,s,source,closed,?_⟩
      intro y small allowed domain
      rcases lt_succ.mp small with before | equal
      · exact answers y before allowed domain
      · subst y
        exact (needed ⟨allowed,domain⟩).elim

theorem Row.keep {c f t w : M} (row : Row h b p s c f)
    (more : Free.Includes p s t w)
    (positive : mark t c f → mark p c f)
    (negative : mark w c f → mark s c f) : Row h b t w c f := by
  obtain ⟨wf,leaf,atoms,bind⟩ := row
  refine ⟨wf,leaf,?_,?_⟩
  · intro j l x y left right
    have old := atoms j l x y left right
    exact ⟨fun equal => ⟨fun hit => (old.1 equal).1 (positive hit),
      fun hit => (old.1 equal).2 (negative hit)⟩,
      fun equal => ⟨fun hit => (old.2 equal).1 (positive hit),
        fun hit => (old.2 equal).2 (negative hit)⟩⟩
  · intro j body degree equal rank
    constructor
    · intro yes x allowed domain
      obtain ⟨g,next,forced⟩ := (bind j body degree equal rank).1
        (positive yes) x allowed domain
      exact ⟨g,next,forced.mono more⟩
    · intro no
      obtain ⟨x,domain,allowed,g,next,forced⟩ := (bind j body degree equal rank).2
        (negative no)
      exact ⟨x,domain,allowed,g,next,forced.mono more⟩

theorem appendLowerParent (source : Mask h b p s) (closed : RankPersistent.Closed r p s)
    (wf : WF a) (rank : Degree (atom 4 i a) r)
    (responses : ∀ x, (lt x b ∨ chart selector i a e x) → names h x →
      ∃ f, Next e i x f ∧ LocalForces p s a f True) :
    ∃ t, Mask h b t s ∧ RankPersistent.Closed (S r) t s ∧ Free.Includes p s t s ∧
      mark t (atom 4 i a) e ∧ Slice t r p ∧ Slice s r s := by
  have parentExcluded (f : M) : ¬ (mark p (atom 4 i a) f ∨ mark s (atom 4 i a) f) := by
    intro hit
    obtain ⟨_,q,degree,small⟩ := closed _ f hit
    rw [KeyDegree.unique degree rank] at small
    exact lt_irrefl _ small
  obtain ⟨one,singleton⟩ := Diagonal.singleton (atom 4 i a) e
  obtain ⟨t,joined⟩ := Join.combine p one
  have more : Free.Includes p s t s :=
    ⟨fun c f hit => (joined c f).mpr (.inl hit),fun _ _ hit => hit⟩
  have left : Slice t r p := by
    intro c f
    constructor
    · intro hit
      exact ⟨more.1 c f hit,closed c f (.inl hit)⟩
    · rintro ⟨hit,member⟩
      rcases (joined c f).mp hit with old | extra
      · exact old
      · obtain ⟨rfl,rfl⟩ := (singleton c f).mp extra
        obtain ⟨_,q,degree,small⟩ := member
        rw [KeyDegree.unique degree rank] at small
        exact (lt_irrefl _ small).elim
  have right : Slice s r s :=
    fun c f => ⟨fun hit => ⟨hit,closed c f (.inr hit)⟩,fun hit => hit.1⟩
  have parent : Row h b t s (atom 4 i a) e := by
    refine ⟨RawTree.wfAllIntro i wf,⟨i,a,.inr (.inr rfl)⟩,?_,?_⟩
    · intro j l x y _ _
      constructor
      · intro equal
        have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
        omega
      · intro equal
        have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
        omega
    · intro j body q equal degree
      have sameBinder : i = j := (pair_inj (pair_inj equal).2).1
      have sameBody : a = body := (pair_inj (pair_inj (pair_inj equal).2).2).1
      subst j body
      have sameRank : q = r := KeyDegree.unique degree rank
      subst q
      constructor
      · intro _ x allowed domain
        obtain ⟨f,next,forced⟩ := responses x allowed domain
        exact ⟨f,next,p,s,left,right,forced⟩
      · intro hit
        exact (parentExcluded e (.inr hit)).elim
  have closed' : RankPersistent.Closed (S r) t s := by
    intro c f hit
    rcases hit with yes | no
    · rcases (joined c f).mp yes with old | extra
      · exact (closed c f (.inl old)).mono (le_of_lt (lt_succ_self r))
      · obtain ⟨rfl,rfl⟩ := (singleton c f).mp extra
        exact ⟨RawTree.wfAllIntro i wf,r,rank,lt_succ_self r⟩
    · exact (closed c f (.inr no)).mono (le_of_lt (lt_succ_self r))
  refine ⟨t,?_,closed',more,(joined _ _).mpr (.inr ((singleton _ _).mpr ⟨rfl,rfl⟩)),left,right⟩
  intro c f hit
  by_cases newPoint : mark one c f
  · obtain ⟨rfl,rfl⟩ := (singleton c f).mp newPoint
    exact parent
  have oldPositive : mark t c f → mark p c f :=
    fun yes => ((joined c f).mp yes).resolve_right newPoint
  exact (source c f (hit.imp_left oldPositive)).keep more oldPositive id

/-- Every response has an actual new mask confined below the parent
degree. The conclusion supplies a fixed persistent parent mark. -/
theorem genLower (wf : WF a) (rank : Degree (atom 4 i a) r)
    (good : ∀ x, names h x → ∀ f, Next e i x f → ∀ b,
      ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧ LocalForces p s a f True) :
    ∃ p, Live h p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True ∧
      (∀ b, ∃ u v, Mask h b u v ∧ Free.Includes p (num 0) u v ∧
        RankPersistent.Closed (S r) u v) := by
  obtain ⟨one,singleton⟩ := Diagonal.singleton (atom 4 i a) e
  have marked : mark one (atom 4 i a) e := (singleton _ _).mpr ⟨rfl,rfl⟩
  have extensions (b : M) : ∃ u v, Mask h b u v ∧
      Free.Includes one (num 0) u v ∧ RankPersistent.Closed (S r) u v := by
    let limit := Tower.lim (S (S (add e a)))
    obtain ⟨p,s,source,closed,answers⟩ :=
      collectLower (b := b) (r := r) (add b limit)
        (fun x domain f next => good x domain f next b)
    have all : ∀ x, (lt x b ∨ chart selector i a e x) → names h x →
        ∃ f, Next e i x f ∧ LocalForces p s a f True := by
      intro x allowed domain
      have below : lt x (add b limit) := allowed.elim
        (fun low => lt_of_lt_of_le low (le_add_right b limit))
        (fun chosen => lt_of_lt_of_le ((Tower.eligible i a e x).mp chosen).1
          (le_add_left b limit))
      exact answers x below allowed domain
    obtain ⟨u,mask,low,_,hit,_,_⟩ := appendLowerParent source closed wf rank all
    refine ⟨u,s,mask,⟨?_,?_⟩,low⟩
    · intro c f yes
      obtain ⟨rfl,rfl⟩ := (singleton c f).mp yes
      exact hit
    · intro c f no
      exact (not_lt_zero _ (Names.bit_lt no)).elim
  refine ⟨one,?_,marked,LocalForces.byPositive marked,extensions⟩
  intro b
  obtain ⟨u,v,mask,keep,_⟩ := extensions b
  exact ⟨u,v,mask,keep⟩

/-- In particular a genuine raw logical axiom can occur under a
new universal. This is a concrete new certificate, not a hypothesis
that a full truth predicate already validates generalization. -/
theorem genRaw {o : M} (wf : WF a) (checked : LA2.Checker.Cases o a)
    (h i e : M) :
    ∃ p, Live h p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True := by
  obtain ⟨r,rank⟩ := KeyDegree.total (atom 4 i a)
  have good (x : M) (_ : names h x) (f : M) (_ : Next e i x f) (b : M) :
      ∃ p s, Mask h b p s ∧ RankPersistent.Closed r p s ∧ LocalForces p s a f True := by
    refine ⟨num 0,num 0,Mask.empty h b,?_,?_⟩
    · intro c g hit
      exact hit.elim (fun yes => (not_lt_zero _ (Names.bit_lt yes)).elim)
        (fun no => (not_lt_zero _ (Names.bit_lt no)).elim)
    · intro t table
      exact iff_of_true (table.logical checked (lt_succ_self a)) trivial
  obtain ⟨p,live,hit,forced,_⟩ := genLower wf rank good
  exact ⟨p,live,hit,forced⟩

#print axioms genRaw
#print axioms mergeClosed
#print axioms collectLower
#print axioms appendLowerParent
#print axioms genLower
end LTF.RULES.RankTail
