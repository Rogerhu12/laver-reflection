import LTF.TOP2.LanguageChartsRestrict
import LTF.TOP2.TableAtom

/-!
# Recovering membership on a bounded chart

Append a color missing the two values compared. The common omissions
with the two original colors force the new omissions to be those two
values. The height test is applied to the restriction to the second
coordinate and the new color. Equal values are handled by asymmetry.
-/
namespace LTF.TOP2.RangeCut.Chart
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V U s t : α} {m i j k : Nat}
    {C : Chart r W V} {v : Env r V}

private theorem scanColor (C : Chart r W V) (j : Nat) (x : Point r V) (s : α) :
    (∃ a, r a s ∧ r a (C.color j) ∧ r x.val a) ↔ r (C.tag j x) s := by
  constructor
  · rintro ⟨a,ha,aj,hit⟩
    obtain ⟨y,rfl⟩ := (C.labels j a).mp aj
    have e := (C.member j x y).mp hit
    exact congrArg (C.tag j) e.symm ▸ ha
  · exact fun h => ⟨_,h,C.tagged j x,(C.member j x x).mpr rfl⟩

private theorem atColors (f : Independent r W U) (b : C.Block (m+1) U)
    (hj : j < m) :
    ∃ D, ∀ t, SubsetOf r t U → OneGap r (C.color j) t → Gaps r true (C.color m) t →
      ∀ z y : Point r V, (∀ x, r (C.tag j x) t ↔ x ≠ y) →
        (∀ x, r (C.tag m x) t ↔ x ≠ z ∧ x ≠ y) →
        (r t D ↔ r z.val y.val) := by
  have frame := C.toPalette.frame C.below C.closed ⟨C.seed.val,C.seed.property⟩ (Nat.ne_of_lt hj)
  obtain ⟨A,law⟩ := C.data.atom C.prev C.asymm frame
  obtain ⟨D,project⟩ := restrictedRow f b (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self m)
    true (C.data.mem A)
  refine ⟨D,?_⟩
  intro t sub one gaps z y left right
  obtain ⟨u,proj⟩ := C.projection j m (C.data.rank.containSubset f.inside sub)
  have uw := C.data.rank.containSubset f.inside
    (show SubsetOf r u U from fun a h => sub a ((proj a).mp h).1)
  refine (project t u sub one gaps proj).trans
    (law u z.val y.val uw z.property y.property (fun a h => ((proj a).mp h).2) ?_ ?_)
  · intro x hx
    let p : Point r V := ⟨x,hx⟩
    refine (scanColor C j p u).trans ((proj.left _ (C.tagged j p)).trans
      ((left p).trans ?_))
    exact ⟨fun ne e => ne (Subtype.ext e),fun ne e => ne (congrArg Subtype.val e)⟩
  · intro x hx
    let p : Point r V := ⟨x,hx⟩
    refine (scanColor C m p u).trans ((proj.right _ (C.tagged m p)).trans
      ((right p).trans ?_))
    have neq (w : Point r V) : p ≠ w ↔ x ≠ w.val :=
      ⟨fun ne e => ne (Subtype.ext e),fun ne e => ne (congrArg Subtype.val e)⟩
    exact and_congr (neq z) (neq y)

private def Extended (C : Chart r W V) (U : α) (m i j : Nat) (t : α) :=
  SubsetOf r t U ∧ (∀ k, k < m → OneGap r (C.color k) t) ∧
    Gaps r true (C.color m) t ∧ C.Shared i m t ∧ C.Shared j m t

private theorem extendedRow (f : Independent r W U) (b : C.Block (m+1) U)
    (hi : i < m) (hj : j < m) : Rep r W (C.Extended U m i j) := by
  have new := Nat.lt_succ_self m
  obtain ⟨A,first⟩ := sharedRow f b (Nat.lt_succ_of_lt hi) new true
  obtain ⟨B,second⟩ := sharedRow f b (Nat.lt_succ_of_lt hj) new true
  apply (C.data.both (prefixRow f b m (Nat.le_succ m))
    (C.data.both (gapsRow f b new true) (C.data.both (C.data.mem A) (C.data.mem B)))).congr
  intro t _
  constructor
  · rintro ⟨⟨sub,old⟩,⟨_,g⟩,a,b'⟩
    exact ⟨sub,old,g,(first t sub (old i hi) g).mp a,(second t sub (old j hj) g).mp b'⟩
  · rintro ⟨sub,old,g,a,b'⟩
    exact ⟨⟨sub,old⟩,⟨sub,g⟩,(first t sub (old i hi) g).mpr a,
      (second t sub (old j hj) g).mpr b'⟩

private theorem fixedAt (h : C.Code m v s) (hi : i < m) (sub : SubsetOf r s t)
    (one : OneGap r (C.color i) t) (x : Point r V) :
    r (C.tag i x) t ↔ x ≠ v i := by
  have exactOne : Gaps r false (C.color i) t := one
  exact ⟨fun e => (h.atTag hi x).mp
    (exactOne.preserves (h.one hi) sub _ (C.tagged i x) e),
    fun e => sub _ ((h.atTag hi x).mpr e)⟩

private theorem lastTwo (h : C.Code m v s) (hi : i < m) (hj : j < m)
    (ne : v i ≠ v j) (sub : SubsetOf r s t) (e : C.Extended U m i j t) (x : Point r V) :
    r (C.tag m x) t ↔ x ≠ v i ∧ x ≠ v j := by
  have missing (k : Nat) (hk : k < m) (share : C.Shared k m t) :
      Missing r (C.color m) t (C.tag m (v k)) := by
    obtain ⟨y,old,new⟩ := share
    have eq : y = v k := Classical.byContradiction fun bad =>
      old ((fixedAt h hk sub (e.2.1 k hk) y).mpr bad)
    subst y
    exact ⟨C.tagged _ _,new⟩
  have left := missing i hi e.2.2.2.1
  have right := missing j hj e.2.2.2.2
  have diff : C.tag m (v i) ≠ C.tag m (v j) := fun eq => ne (C.inject _ _ _ _ eq).2
  constructor
  · exact fun hit => ⟨fun eq => left.2 (congrArg (C.tag m) eq ▸ hit),
      fun eq => right.2 (congrArg (C.tag m) eq ▸ hit)⟩
  · rintro ⟨ni,nj⟩
    apply Classical.byContradiction
    intro miss
    rcases twoOnly e.2.2.1.1 left right diff
        (show Missing r (C.color m) t (C.tag m x) from ⟨C.tagged _ _,miss⟩) with eq|eq
    · exact ni (C.inject _ _ _ _ eq).2
    · exact nj (C.inject _ _ _ _ eq).2

private theorem extend (b : C.Block (m+1) U) (h : C.Code m v s)
    (hi : i < m) (hj : j < m) (ne : v i ≠ v j) :
    ∃ t, SubsetOf r s t ∧ C.Extended U m i j t := by
  let z := C.tag m (v i)
  let y := C.tag m (v j)
  obtain ⟨A,two⟩ := C.data.rows.two z y
  obtain ⟨B,diff⟩ := C.data.diff (C.color m) A
  obtain ⟨t,row⟩ := C.data.rows.join s B
  have fresh (a : α) (ha : r a s) : ¬ r a (C.color m) := by
    obtain ⟨k,hk,x,e,_⟩ := (h a).mp ha
    exact C.apart (Nat.ne_of_lt hk) ((C.labels k a).mpr ⟨x,e⟩)
  have sub : SubsetOf r s t := fun a e => (row a).mpr (.inl e)
  have tu : SubsetOf r t U := by
    intro a at'
    rcases (row a).mp at' with hit|hit
    · obtain ⟨k,hk,x,e,_⟩ := (h a).mp hit
      exact b.sub (Nat.lt_succ_of_lt hk) a ((C.labels k a).mpr ⟨x,e⟩)
    · exact b.sub (Nat.lt_succ_self m) a ((diff a).mp hit).1
  have old (k : Nat) (hk : k < m) : OneGap r (C.color k) t := by
    have one : Gaps r false (C.color k) s := h.one hk
    change Gaps r false (C.color k) t
    apply one.restrict
    intro a ca
    exact ⟨fun a' => ((row a).mp a').resolve_right
      (fun e => C.apart (Nat.ne_of_lt hk) ca ((diff a).mp e).1),sub a⟩
  have new (a : α) : Missing r (C.color m) t a ↔ a = z ∨ a = y := by
    constructor
    · rintro ⟨ca,miss⟩
      apply (two a).mp
      exact Classical.byContradiction fun e => miss ((row a).mpr (.inr ((diff a).mpr ⟨ca,e⟩)))
    · intro eq
      have ca : r a (C.color m) :=
        eq.elim (fun e => e.symm ▸ C.tagged m (v i)) (fun e => e.symm ▸ C.tagged m (v j))
      refine ⟨ca,?_⟩
      intro hit
      exact ((row a).mp hit).elim (fun as' => fresh _ as' ca)
        (fun ab => ((diff a).mp ab).2 ((two a).mpr eq))
  have left := (new z).mpr (.inl rfl)
  have right := (new y).mpr (.inr rfl)
  have gaps : Gaps r true (C.color m) t := by
    refine ⟨⟨z,y,new⟩,?_⟩
    rintro ⟨a,one⟩
    exact ne (C.inject m m (v i) (v j) (((one z).mp left).trans ((one y).mp right).symm)).2
  have absent (k : Nat) (hk : k < m) : ¬ r (C.tag k (v k)) t :=
    fun hit => (fixedAt h hk sub (old k hk) _).mp hit rfl
  exact ⟨t,sub,tu,old,gaps,⟨v i,absent i hi,left.2⟩,v j,absent j hj,right.2⟩

/-- A member test on any two original coordinates. The auxiliary
color m is removed before the resulting chart predicate is used. -/
theorem element (C : Chart r W V) (hi : i < m) (hj : j < m) :
    C.Select m (fun v => r (v i).val (v j).val) := by
  obtain ⟨U,f,b⟩ := C.frame (m+1)
  obtain ⟨D,law⟩ := atColors f b hj
  obtain ⟨A,row⟩ := C.data.both (extendedRow f b hi hj) (C.data.mem D)
  obtain ⟨E,equal⟩ := C.equal hi hj
  apply C.fromRep (C.data.both (C.data.compl (C.data.mem E)) (C.data.down A))
  intro v s h
  have read (t : α) (sub : SubsetOf r s t) (e : C.Extended U m i j t) (ne : v i ≠ v j) :=
    law t e.1 (e.2.1 j hj) e.2.2.1 (v i) (v j)
      (fixedAt h hj sub (e.2.1 j hj)) (lastTwo h hi hj ne sub e)
  constructor
  · rintro ⟨no,t,_,hit,sub⟩
    obtain ⟨_,e,yes⟩ := (row t).mp hit
    exact (read t sub e (fun bad => no ((equal _ _ h).mpr (congrArg Subtype.val bad)))).mp yes
  · intro yes
    have diff : (v i).val ≠ (v j).val := by
      intro bad
      have self : r (v j).val (v j).val := bad ▸ yes
      exact C.asymm _ _ self self
    have ne : v i ≠ v j := fun e => diff (congrArg Subtype.val e)
    obtain ⟨t,sub,e⟩ := extend b h hi hj ne
    have tw := C.data.rank.containSubset f.inside e.1
    exact ⟨fun hit => diff ((equal v s h).mp hit),t,tw,
      (row t).mpr ⟨tw,e,(read t sub e ne).mpr yes⟩,sub⟩

#print axioms element
end LTF.TOP2.RangeCut.Chart
