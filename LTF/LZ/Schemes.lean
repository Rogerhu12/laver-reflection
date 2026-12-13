import LTF.LZ.Boolean
import LTF.L1.ZF

/-! Read the actual separation and replacement programs in a Boolean
diagram. Both sides of the output biconditional are false because every
membership atom is false. The matrix need not be an external formula.
The closure proof below allows either branch at every internal name. -/
namespace LTF.LZ
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode
open LTF.B.Raw (A)

variable {M : Type} [Ops M]

def TrueCode (x : M) : Prop :=
  ∀ T : M → Prop, Definable T → ∀ q, lt x q → Eval T q → T x

namespace Scheme
set_option maxRecDepth 4096
variable {a b : A} {p u q : M} {T : M → Prop}

private theorem tagOne {k : Nat} (h : Runs (.tag k [a]) p u) :
    ∃ x, Runs a p x ∧ u = one k x := by
  obtain ⟨t,l,ht,hl,e⟩ := runPair h
  obtain ⟨x,z,hx,hz,f⟩ := runPair hl
  refine ⟨x,hx,?_⟩
  rw [e,runLit ht,f,runLit hz] <;> rfl

private theorem tagTwo {k : Nat} (h : Runs (.tag k [a,b]) p u) :
    ∃ x y, Runs a p x ∧ Runs b p y ∧ u = two k x y := by
  obtain ⟨t,l,ht,hl,e⟩ := runPair h
  obtain ⟨x,r,hx,hr,f⟩ := runPair hl
  obtain ⟨y,z,hy,hz,g⟩ := runPair hr
  refine ⟨x,y,hx,hy,?_⟩
  rw [e,runLit ht,f,g,runLit hz] <;> rfl

private def Yes (T : M → Prop) (q : M) (a : A) :=
  ∀ p u, Runs a p u → lt u q → T u

private def No (T : M → Prop) (q : M) (a : A) :=
  ∀ p u, Runs a p u → lt u q → ¬ T u

private theorem memNo (e : Eval T q) (a b : A) : No T q (memA a b) := by
  intro w v h l
  obtain ⟨x,y,_,_,rfl⟩ := tagTwo (k := 1) (a := a) (b := b) h
  exact e.atom 1 (by decide) x y l

variable [IsPA M]
open LTF.LZ.Boolean (smallerOne smallerLeft smallerRight)

private theorem negYes (e : Eval T q) (ha : No T q a) : Yes T q (negA a) := by
  intro w v h l
  obtain ⟨x,hx,rfl⟩ := tagOne (k := 2) (a := a) h
  exact (e.neg x l).mpr (ha w x hx (lt_trans (smallerOne 2 x) l))

private theorem negNo (e : Eval T q) (ha : Yes T q a) : No T q (negA a) := by
  intro w v h l t
  obtain ⟨x,hx,rfl⟩ := tagOne (k := 2) (a := a) h
  exact (e.neg x l).mp t (ha w x hx (lt_trans (smallerOne 2 x) l))

private theorem allYes (e : Eval T q) (i : A) (ha : Yes T q a) : Yes T q (allA i a) := by
  intro w v h l
  obtain ⟨x,y,_,hy,rfl⟩ := tagTwo (k := 4) (a := i) (b := a) h
  exact (e.all x y l).mpr (ha w y hy (lt_trans (smallerRight 4 x y) l))

private theorem allNo (e : Eval T q) (i : A) (ha : No T q a) : No T q (allA i a) := by
  intro w v h l t
  obtain ⟨x,y,_,hy,rfl⟩ := tagTwo (k := 4) (a := i) (b := a) h
  exact ha w y hy (lt_trans (smallerRight 4 x y) l) ((e.all x y l).mp t)

private theorem impLeft (e : Eval T q) (ha : No T q a) (b : A) : Yes T q (impA a b) := by
  intro w v h l
  obtain ⟨x,y,hx,_,rfl⟩ := tagTwo (k := 3) (a := a) (b := b) h
  exact (e.imp x y l).mpr fun t => (ha w x hx (lt_trans (smallerLeft 3 x y) l) t).elim

private theorem impRight (e : Eval T q) (a : A) (hb : Yes T q b) : Yes T q (impA a b) := by
  intro w v h l
  obtain ⟨x,y,_,hy,rfl⟩ := tagTwo (k := 3) (a := a) (b := b) h
  exact (e.imp x y l).mpr fun _ => hb w y hy (lt_trans (smallerRight 3 x y) l)

private theorem impNo (e : Eval T q) (ha : Yes T q a) (hb : No T q b) :
    No T q (impA a b) := by
  intro w v h l t
  obtain ⟨x,y,hx,hy,rfl⟩ := tagTwo (k := 3) (a := a) (b := b) h
  exact hb w y hy (lt_trans (smallerRight 3 x y) l)
    ((e.imp x y l).mp t (ha w x hx (lt_trans (smallerLeft 3 x y) l)))

private theorem exYes (e : Eval T q) (i : A) (ha : Yes T q a) : Yes T q (exA i a) :=
  negYes e (allNo e i (negNo e ha))

private theorem exNo (e : Eval T q) (i : A) (ha : No T q a) : No T q (exA i a) :=
  negNo e (allYes e i (negYes e ha))

private theorem andNo (e : Eval T q) (ha : No T q a) (b : A) : No T q (andA a b) :=
  negNo e (impLeft e ha (negA b))

private theorem bothFalse (e : Eval T q) (ha : No T q a) (hb : No T q b) :
    Yes T q (iffA a b) :=
  negYes e (impNo e (impLeft e ha b) (negNo e (impLeft e hb a)))

theorem separation (e : Eval T q) : Yes T q sepA :=
  allYes e _ (exYes e _ (allYes e _
    (bothFalse e (memNo e _ _) (andNo e (memNo e _ _) .id))))

theorem replacement (e : Eval T q) : Yes T q replA :=
  allYes e _ (impRight e _ (exYes e _ (allYes e _
    (bothFalse e (memNo e _ _) (exNo e _ (andNo e (memNo e _ _) .id))))))

/-- A closure step at i can skip i or insert its universal binder.
This disjunction requires no decidability of free names from outside
the model and does not assume that the span is standard. -/
private theorem stepCases {w x j : M} (h : Runs bindStep (pair u (pair j x)) w) :
    w = x ∨ w = two 4 j x := by
  have hi : ∀ t, Runs A.id.tl.hd (pair u (pair j x)) t → t = j :=
    fun _ ht => hdOf (a := A.id.tl) (q := x) (fun _ hh => sndOf hh) ht
  have hx : ∀ t, Runs A.id.tl.tl (pair u (pair j x)) t → t = x :=
    fun _ ht => tlOf (a := A.id.tl) (p := j) (fun _ hh => sndOf hh) ht
  unfold bindStep at h
  obtain ⟨_,_,_,_,⟨_,yes⟩|⟨_,no⟩⟩ := runIf h
  · obtain ⟨i',x',hi',hx',ew⟩ :=
      tagTwo (k := 4) (a := A.id.tl.hd) (b := A.id.tl.tl) yes
    right
    rw [ew,hi i' hi',hx x' hx']
  · exact Or.inl (hx w no)

private def MatrixCover (T : M → Prop) (q u k : M) : Prop :=
  ∃ s, mark s (num 0) u ∧
    (∀ j x, mark s j x → lt x q → T x) ∧
    (∀ j, lt j k → ∀ x, mark s j x → mark s (S j) x ∧ mark s (S j) (two 4 j x))

omit [IsPA M] in
private theorem coverDef (d : Definable T) (q u : M) : Definable (MatrixCover T q u) := by
  change Definable (fun k => MatrixCover T q u k)
  unfold MatrixCover mark bit two pair S
  definable

private theorem initial (h : lt u q → T u) : MatrixCover T q u (num 0) := by
  have hd : Definable (fun j : M => j = pair (num 0) u) :=
    dp_eq (dt_var 0) (dt_const (pair (num 0) u))
  obtain ⟨s,put,get⟩ := table hd (S (pair (num 0) u))
  refine ⟨s,put _ (lt_succ_self _) rfl,?_,fun j hj => (not_lt_zero j hj).elim⟩
  intro j y hy
  rw [(pair_inj (get _ hy)).2]
  exact h

private theorem short {s j x : M} (h : mark s j x) : lt (pair j x) s := by
  obtain ⟨l,_,r,_,eq⟩ := h
  rw [eq]
  exact lt_of_lt_of_le (fst_lt_pair _ l) (le_add_right _ _)

/-- At a new time k+1 retain all old marked values up to k, and
allow every value satisfying the truth condition within a bound
large enough for both continuations of every marked value at k. -/
private theorem extend (d : Definable T) (e : Eval T q) {k : M}
    (c : MatrixCover T q u k) : MatrixCover T q u (S k) := by
  obtain ⟨s,h0,ok,closed⟩ := c
  let B := pair (S (num 4)) (pair (S k) (pair s (S (num 0))))
  have sb : lt s B :=
    lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
  let C := pair (S (S k)) B
  have sc : lt s C := lt_trans sb (snd_lt_pair _ _)
  let P := fun r : M => ∃ j x, r = pair j x ∧
    (lt j (S k) → mark s j x) ∧ (lt x q → T x)
  have hd : Definable P := by
    unfold P mark bit pair S
    definable
  obtain ⟨t,put,get⟩ := table hd C
  have keep {j x : M} (h : mark s j x) : mark t j x :=
    put _ (lt_trans (short h) sc) ⟨j,x,rfl,fun _ => h,ok j x h⟩
  have read {j x : M} (h : mark t j x) :
      (lt j (S k) → mark s j x) ∧ (lt x q → T x) := by
    obtain ⟨i,y,eq,hh⟩ := get _ h
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact hh
  refine ⟨t,keep h0,fun _ _ h => (read h).2,?_⟩
  intro j hj x h
  have old := (read h).1 hj
  rcases lt_succ.mp hj with less | equal
  · exact ⟨keep (closed j less x old).1,keep (closed j less x old).2⟩
  · subst j
    have xs := lt_trans (snd_lt_pair _ _) (short old)
    have write (y : M) (hy : lt y B) (good : lt y q → T y) : mark t (S k) y :=
      put _ (pair_lt_pair (lt_succ_self _) hy)
        ⟨S k,y,rfl,fun g => (lt_irrefl _ g).elim,good⟩
    refine ⟨write x (lt_trans xs sb) (ok k x old),write (two 4 k x) ?_ ?_⟩
    · exact pair_lt_pair (lt_succ_self _)
        (pair_lt_pair (lt_succ_self _) (pair_lt_pair xs (lt_succ_self _)))
    · intro hy
      exact (e.all k x hy).mpr (ok k x old (lt_trans (smallerRight 4 k x) hy))

theorem closure {c : M} (h : Runs closeA u c) (v : TrueCode u) : TrueCode c := by
  intro T d q l e
  unfold closeA at h
  obtain ⟨x,hx,k,_,force⟩ := runPrim h
  rw [runId hx] at force
  have base : MatrixCover T q u (num 0) := initial (fun h0 => v T d q h0 e)
  obtain ⟨s,h0,ok,closed⟩ := induction_on (S k) (coverDef d q u) base
    (fun _ => extend d e)
  refine ok k c (force s ⟨h0,?_⟩) l
  rintro j ⟨a,ha⟩ y w hy hw
  have hj : lt j (S k) := lt_succ.mpr (by rw [ha]; exact le_add_right _ _)
  rcases stepCases hw with skip | bind
  · rw [skip]
    exact (closed j hj y hy).1
  · rw [bind]
    exact (closed j hj y hy).2

end Scheme

variable [IsPA M] {p u c : M}

theorem sepTrue (h : Runs sepA p u) : TrueCode u :=
  fun _ _ _ l e => Scheme.separation e p u h l

theorem replTrue (h : Runs replA p u) : TrueCode u :=
  fun _ _ _ l e => Scheme.replacement e p u h l

theorem closeTrue (h : Runs closeA u c) (v : TrueCode u) : TrueCode c :=
  Scheme.closure h v

end LTF.LZ
