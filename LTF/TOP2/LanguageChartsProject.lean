import LTF.TOP2.LanguageCharts

/-!
# Quantifier projection and recovery of the distinguished variable

The added graph must be a genuine chart of width m+1. Inclusion
between two charts forces equality on each old slot, because both
omit exactly one label in that color. At width one we recover the
omitted label by disjointness and its value by intersection with V.
-/
namespace LTF.TOP2.RangeCut.Chart
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V U s t : α} {m i : Nat}
    {C : Chart r W V} {v : Env r V} {P : Env r V → Prop}

theorem extract (C : Chart r W V) {i : Nat} (one : OneGap r (C.color i) s) :
    ∃ x : Point r V, ∀ y, r (C.tag i y) s ↔ y ≠ x := by
  obtain ⟨a,gap⟩ := one
  obtain ⟨x,hx⟩ := (C.labels i a).mp ((gap a).mpr rfl).1
  refine ⟨x,fun y => ⟨?_,?_⟩⟩
  · rintro hit rfl
    exact ((gap _).mpr hx.symm).2 hit
  · intro ne
    apply Classical.byContradiction
    intro miss
    exact ne (C.inject _ _ _ _ (((gap _).mp ⟨C.tagged i y,miss⟩).trans hx)).2

theorem realize (b : C.Block m U) (sub : SubsetOf r s U)
    (each : ∀ i, i < m → OneGap r (C.color i) s) :
    ∃ v : Env r V, C.Code m v s := by
  have slot (i : Nat) : ∃ x : Point r V, i < m → ∀ y, r (C.tag i y) s ↔ y ≠ x := by
    by_cases hi : i < m
    · obtain ⟨x,h⟩ := C.extract (each i hi)
      exact ⟨x,fun _ => h⟩
    · exact ⟨C.seed,fun h => (hi h).elim⟩
  let v := fun i => Classical.choose (slot i)
  have law (i : Nat) := Classical.choose_spec (slot i)
  refine ⟨v,fun a => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨i,hi,h⟩ := (b a).mp (sub a hit)
    obtain ⟨x,rfl⟩ := (C.labels i a).mp h
    exact ⟨i,hi,x,rfl,(law i hi x).mp hit⟩
  · rintro ⟨i,hi,x,rfl,ne⟩
    exact (law i hi x).mpr ne

theorem prefixRow (f : Independent r W U) (b : C.Block m U) (k : Nat) (le : k ≤ m) :
    Rep r W (fun s => SubsetOf r s U ∧ ∀ i, i < k → OneGap r (C.color i) s) := by
  induction k with
  | zero =>
    apply (C.data.sub U).congr
    exact fun s _ => ⟨fun h => ⟨h,fun i hi => (Nat.not_lt_zero i hi).elim⟩,And.left⟩
  | succ k ih =>
    have old := ih (Nat.le_of_succ_le le)
    have next := C.data.oneGap C.prev C.asymm f (b.sub (Nat.lt_of_succ_le le))
    apply (C.data.both old next).congr
    intro s _
    constructor
    · rintro ⟨⟨sub,all⟩,_,one⟩
      refine ⟨sub,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact all i h
      · subst i
        exact one
    · rintro ⟨sub,all⟩
      exact ⟨⟨sub,fun i hi => all i (Nat.lt_succ_of_lt hi)⟩,
        sub,all k (Nat.lt_succ_self k)⟩

theorem legal (C : Chart r W V) (m : Nat) :
    Rep r W (fun s => ∃ v : Env r V, C.Code m v s) := by
  obtain ⟨A,f,b⟩ := C.frame m
  apply (prefixRow f b m (Nat.le_refl m)).congr
  intro s _
  exact ⟨fun h => realize b h.1 h.2,fun ⟨_,h⟩ => ⟨h.small b,fun _ hi => h.one hi⟩⟩

theorem restore {u : Env r V} (h : C.Code m v s) (g : C.Code (m+1) u t)
    (sub : SubsetOf r s t) : C.Code (m+1) (bind v m (u m)) t := by
  have same (i : Nat) (hi : i < m+1) : u i = bind v m (u m) i := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · simp only [bind,if_neg (Nat.ne_of_lt e)]
      apply Classical.byContradiction
      intro ne
      exact (g.atTag hi _).mp (sub _ ((h.atTag e _).mpr ne)) rfl
    · subst i
      exact (bindHere v m (u m)).symm
  intro a
  refine (g a).trans ⟨?_,?_⟩
  · rintro ⟨i,hi,x,e,ne⟩
    exact ⟨i,hi,x,e,fun bad => ne (bad.trans (same i hi).symm)⟩
  · rintro ⟨i,hi,x,e,ne⟩
    exact ⟨i,hi,x,e,fun bad => ne (bad.trans (same i hi))⟩

theorem Select.ex (h : C.Select (m+1) P) :
    C.Select m (fun v => ∃ x : Point r V, P (bind v m x)) := by
  obtain ⟨D,read⟩ := h
  obtain ⟨A,row⟩ := C.data.both (C.legal (m+1)) (C.data.mem D)
  apply C.fromRep (C.data.down A)
  intro v s code
  constructor
  · rintro ⟨t,_,hit,sub⟩
    obtain ⟨_,⟨u,g⟩,e⟩ := (row t).mp hit
    exact ⟨u m,(read _ _ (restore code g sub)).mp e⟩
  · rintro ⟨x,yes⟩
    obtain ⟨t,g⟩ := C.codeExists (m+1) (bind v m x)
    refine ⟨t,g.inside,(row t).mpr ⟨g.inside,⟨_,g⟩,(read _ t g).mpr yes⟩,?_⟩
    intro a ha
    obtain ⟨i,hi,y,rfl,ne⟩ := (code a).mp ha
    apply (g.atTag (Nat.lt_succ_of_lt hi) y).mpr
    simpa only [bind,if_neg (Nat.ne_of_lt hi)] using ne

theorem Select.all (h : C.Select (m+1) P) :
    C.Select m (fun v => ∀ x : Point r V, P (bind v m x)) := by
  apply h.neg.ex.neg.congr
  intro v
  exact ⟨fun no x => Classical.byContradiction (fun e => no ⟨x,e⟩),
    fun all ⟨x,e⟩ => e (all x)⟩

/-- The free parameter D is arbitrary. No rank bound is imposed on it. -/
theorem parameter (C : Chart r W V) (hi : i < m) (D : α) :
    C.Select m (fun v => r (v i).val D) := by
  obtain ⟨U,f,b⟩ := C.frame m
  obtain ⟨A,row⟩ := C.data.both (C.data.mem (C.color i))
    (C.data.meets (C.data.both (C.data.mem V) (C.data.mem D)))
  obtain ⟨B,one⟩ := C.data.rows.two A A
  have up := C.data.up C.prev C.asymm U f.inside f.free f.off B
  apply C.fromRep (C.data.compl up)
  intro v s h
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    refine no ⟨h.small b,A,(one A).mpr (.inl rfl),?_⟩
    intro a ha
    obtain ⟨_,ci,x,xa,xv,xd⟩ := (row a).mp ha
    obtain ⟨y,rfl⟩ := (C.labels i a).mp ci
    have e := (C.member i ⟨x,xv⟩ y).mp xa
    exact (h.atTag hi y).mpr (fun eq =>
      absent (congrArg Subtype.val (e.trans eq) ▸ xd))
  · rintro hit ⟨_,t,tb,sub⟩
    have eq := ((one t).mp tb).elim id id
    subst t
    have tag := C.tagged i (v i)
    have tw := C.data.rank.closed _ (C.inside i) _ tag
    exact (h.atTag hi _).mp (sub _ ((row _).mpr
      ⟨tw,tag,(v i).val,(C.member i _ _).mpr rfl,(v i).property,hit⟩)) rfl

theorem Select.finish {T : α → Prop} (a : C.Select 1 (fun v => T (v 0).val)) :
    Rep r V T := by
  obtain ⟨U,f,b⟩ := C.frame 1
  obtain ⟨D,read⟩ := a
  obtain ⟨A,row⟩ := C.data.both (C.legal 1) (C.data.mem D)
  have skip := C.data.avoid C.prev C.asymm U f.inside f.free f.off A
  have labels := C.data.union (C.data.both C.data.singletons skip)
  have values := C.data.union labels
  apply (show Rep r V _ from C.data.trim values (C.data.rank.closed V C.below)).congr
  intro x hx
  let v : Point r V := ⟨x,hx⟩
  constructor
  · rintro ⟨a,_,⟨z,_,⟨_,zu,t,ta,_,away⟩,az⟩,xa⟩
    obtain ⟨_,⟨u,h⟩,td⟩ := (row t).mp ta
    obtain ⟨i,hi,ci⟩ := (b a).mp (zu a az)
    have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    have eq := (h.missing hi a).mp ⟨ci,away a az⟩
    have same := (C.member 0 v (u 0)).mp (eq ▸ xa)
    exact Eq.mp (congrArg (fun y : Point r V => T y.val) same.symm) ((read _ _ h).mp td)
  · intro yes
    obtain ⟨t,h⟩ := C.codeExists 1 (fun _ => v)
    let a := C.tag 0 v
    obtain ⟨z,one⟩ := C.data.rows.two a a
    have az := (one a).mpr (.inl rfl)
    have au := b.sub (Nat.lt_succ_self 0) a (C.tagged 0 v)
    have aw := C.data.rank.closed _ f.inside _ au
    have zw := C.data.rank.doubleton aw aw one
    have eq (w : α) (hw : r w z) := ((one w).mp hw).elim id id
    refine ⟨a,aw,⟨z,zw,⟨⟨a,one⟩,fun w hw => (eq w hw).symm ▸ au,t,
      (row t).mpr ⟨h.inside,⟨_,h⟩,(read _ t h).mpr yes⟩,h.small b,?_⟩,az⟩,
      (C.member 0 v v).mpr rfl⟩
    intro w hw hit
    exact (h.atTag (Nat.lt_succ_self 0) v).mp
      (Eq.mp (congrArg (fun y => r y t) (eq w hw)) hit) rfl

#print axioms legal
#print axioms Select.ex
#print axioms parameter
#print axioms Select.finish
end LTF.TOP2.RangeCut.Chart
