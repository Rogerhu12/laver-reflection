import LTF.TOP2.LanguageOmissions
import LTF.TOP2.LanguagePalette
import LTF.TOP2.LanguageLocal

/-!
# Bounded assignments represented by omissions

There is one color per auxiliary variable. A code contains all labels
of that color except the label of the chosen value. Every code is a
member of the upper rank. The lower carrier need only be transitive.
-/
namespace LTF.TOP2.RangeCut
open LTF.H6.Rank (SubsetOf)
variable {α : Type} {r : α → α → Prop} {W V U s t : α} {m i j : Nat}

structure Chart (r : α → α → Prop) (W V : α) extends Palette r W V where
  data : Data r W
  prev : Previous r
  asymm : ∀ x y, r x y → ¬ r y x
  below : r V W
  closed : G.Closed r V
  seed : Point r V

namespace Chart
variable (C : Chart r W V)

def Block (m : Nat) (U : α) :=
  ∀ a, r a U ↔ ∃ i, i < m ∧ r a (C.color i)

def Code (m : Nat) (v : Env r V) (s : α) :=
  ∀ a, r a s ↔ ∃ i, i < m ∧ ∃ x : Point r V, a = C.tag i x ∧ x ≠ v i

def Select (m : Nat) (P : Env r V → Prop) :=
  ∃ D, ∀ (v : Env r V) (s : α), C.Code m v s → (r s D ↔ P v)

theorem tagged (i : Nat) (x : Point r V) : r (C.tag i x) (C.color i) :=
  (C.labels i _).mpr ⟨x,rfl⟩

theorem apart (ne : i ≠ j) {a : α} (h : r a (C.color i)) : ¬ r a (C.color j) := by
  intro g
  obtain ⟨x,hx⟩ := (C.labels i a).mp h
  obtain ⟨y,hy⟩ := (C.labels j a).mp g
  exact ne (C.inject _ _ _ _ (hx.symm.trans hy)).1

theorem blocks (m : Nat) : ∃ U, r U W ∧ C.Block m U := by
  induction m with
  | zero =>
    let K := C.data.kit
    refine ⟨K.zero,C.data.rank.empty _ K.empty,fun a => ?_⟩
    exact ⟨fun h => (K.empty a h).elim,fun ⟨_,e,_⟩ => (Nat.not_lt_zero _ e).elim⟩
  | succ m ih =>
    obtain ⟨A,aw,block⟩ := ih
    obtain ⟨D,row⟩ := C.data.rows.join A (C.color m)
    obtain ⟨B,_,tr,ab,cb,put⟩ := C.data.rank.common _ _ aw (C.inside m)
    refine ⟨D,put D ?_,fun a => (row a).trans ?_⟩
    · intro a ha
      exact ((row a).mp ha).elim (tr _ ab a) (tr _ cb a)
    · constructor
      · rintro (h|h)
        · obtain ⟨i,hi,ha⟩ := (block a).mp h
          exact ⟨i,Nat.lt_succ_of_lt hi,ha⟩
        · exact ⟨m,Nat.lt_succ_self m,h⟩
      · rintro ⟨i,hi,ha⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
        · exact .inl ((block a).mpr ⟨i,e,ha⟩)
        · subst i
          exact .inr ha

theorem frame (m : Nat) :
    ∃ U, Independent r W U ∧ C.Block m U := by
  obtain ⟨U,uw,block⟩ := C.blocks m
  have label (a : α) (h : r a U) : ∃ j y, a = C.tag j y := by
    obtain ⟨j,_,hj⟩ := (block a).mp h
    exact ⟨j,(C.labels j a).mp hj⟩
  refine ⟨U,⟨uw,?_,?_⟩,block⟩
  · intro a b ha hb
    obtain ⟨i,x,rfl⟩ := label a ha
    obtain ⟨j,y,rfl⟩ := label b hb
    exact C.free i j x y
  · intro a b ha hb
    obtain ⟨i,x,rfl⟩ := label a ha
    exact C.off i x b (fun z h => label z (hb z h))

theorem codeExists (m : Nat) (v : Env r V) : ∃ s, C.Code m v s := by
  induction m with
  | zero =>
    let K := C.data.kit
    exact ⟨K.zero,fun a => ⟨fun h => (K.empty a h).elim,
      fun ⟨_,e,_⟩ => (Nat.not_lt_zero _ e).elim⟩⟩
  | succ m ih =>
    obtain ⟨s,code⟩ := ih
    let z := C.tag m (v m)
    obtain ⟨A,one⟩ := C.data.rows.two z z
    obtain ⟨B,cut⟩ := C.data.diff (C.color m) A
    obtain ⟨t,row⟩ := C.data.rows.join s B
    refine ⟨t,fun a => (row a).trans ?_⟩
    constructor
    · rintro (h|h)
      · obtain ⟨i,hi,q⟩ := (code a).mp h
        exact ⟨i,Nat.lt_succ_of_lt hi,q⟩
      · obtain ⟨ha,miss⟩ := (cut a).mp h
        obtain ⟨x,e⟩ := (C.labels m a).mp ha
        exact ⟨m,Nat.lt_succ_self m,x,e,fun eq =>
          miss ((one a).mpr (.inl (e.trans (congrArg (C.tag m) eq))))⟩
    · rintro ⟨i,hi,x,e,ne⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · exact .inl ((code a).mpr ⟨i,lt,x,e,ne⟩)
      · subst i
        refine .inr ((cut a).mpr ⟨(C.labels m a).mpr ⟨x,e⟩,?_⟩)
        intro ha
        exact ne (C.inject m m x (v m) (e.symm.trans (((one a).mp ha).elim id id))).2

variable {C} {v : Env r V} {P Q : Env r V → Prop}

theorem Block.sub (b : C.Block m U) (hi : i < m) : SubsetOf r (C.color i) U :=
  fun a h => (b a).mpr ⟨i,hi,h⟩

theorem Code.small (h : C.Code m v s) (b : C.Block m U) : SubsetOf r s U := by
  intro a ha
  obtain ⟨i,hi,x,e,_⟩ := (h a).mp ha
  exact b.sub hi a ((C.labels i a).mpr ⟨x,e⟩)

theorem Code.inside (h : C.Code m v s) : r s W := by
  obtain ⟨A,aw,b⟩ := C.blocks m
  exact C.data.rank.containSubset aw (h.small b)

theorem Code.atTag (h : C.Code m v s) (hi : i < m) (x : Point r V) :
    r (C.tag i x) s ↔ x ≠ v i := by
  constructor
  · intro hit
    obtain ⟨j,_,y,e,ne⟩ := (h _).mp hit
    obtain ⟨rfl,rfl⟩ := C.inject i j x y e
    exact ne
  · exact fun ne => (h _).mpr ⟨i,hi,x,rfl,ne⟩

theorem Code.missing (h : C.Code m v s) (hi : i < m) (a : α) :
    Missing r (C.color i) s a ↔ a = C.tag i (v i) := by
  constructor
  · rintro ⟨ha,no⟩
    obtain ⟨x,rfl⟩ := (C.labels i a).mp ha
    exact congrArg (C.tag i) (Classical.byContradiction fun ne =>
      no ((h.atTag hi x).mpr ne))
  · rintro rfl
    exact ⟨C.tagged i _,fun e => (h.atTag hi _).mp e rfl⟩

theorem Code.one (h : C.Code m v s) (hi : i < m) : OneGap r (C.color i) s :=
  ⟨_,h.missing hi⟩

theorem Select.congr (h : C.Select m P) (e : ∀ v, P v ↔ Q v) : C.Select m Q := by
  obtain ⟨A,a⟩ := h
  exact ⟨A,fun v s hs => (a v s hs).trans (e v)⟩

theorem fromRep (C : Chart r W V) {T : α → Prop} (a : Rep r W T)
    (e : ∀ v s, C.Code m v s → (T s ↔ P v)) : C.Select m P := by
  obtain ⟨D,row⟩ := a
  exact ⟨D,fun v s h => (row s).trans
    ⟨fun x => (e v s h).mp x.2,fun x => ⟨h.inside,(e v s h).mpr x⟩⟩⟩

theorem Select.neg (a : C.Select m P) : C.Select m (fun v => ¬ P v) := by
  obtain ⟨A,a⟩ := a
  exact C.fromRep (C.data.compl (C.data.mem A)) (fun v s h => not_congr (a v s h))

theorem Select.conj (a : C.Select m P) (b : C.Select m Q) :
    C.Select m (fun v => P v ∧ Q v) := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := b
  exact C.fromRep (C.data.both (C.data.mem A) (C.data.mem B))
    (fun v s h => and_congr (a v s h) (b v s h))

end Chart
#print axioms Chart.frame
#print axioms Chart.codeExists
#print axioms Chart.Code.inside
end LTF.TOP2.RangeCut
