import LTF.B.FromTape.Walk
import LTF.B.FromTape.SlotAtoms
import LTF.B.FromTape.Paired

/-! Prefix openings cannot change either zero row. Opening the result
name gives an empty-set predicate and a localized zero at that same
name. The binder in the first predicate stays at the original S z. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Fresh (Shift)
open Change (Result)
open Translate (localZero high)
open Translate.Graph (emptyZ)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {x y z i j d C a b u v t : M}

private def Zeros (z y i _D a b : M) :=
  ¬ lt z i → ¬ lt y i → a = Translate.emptyAt z ∧ b = localZero (high y)

variable [IsPA M]

private theorem stays (t : M) (ne : x ≠ i) : Source.Change i t x x := .inr ⟨ne,rfl⟩

theorem zeroSource (m : Source.Change i t z x) (e : S z ≠ i) :
    Result i t (Translate.emptyAt z) (emptyZ x (S z)) :=
  Result.all e (Result.mem (stays t e) m).neg

theorem zeroTarget (m : Source.Change i t z x) (e : num 0 ≠ i) :
    Result i t (localZero z) (localZero x) := by
  have fixed : Result i t (num (B.nm 0 0).code) (num (B.nm 0 0).code) := by
    apply Result.frozen (B.nm 0 0)
    intro n hn
    by_cases h : n = 0
    · subst n
      exact e
    rw [B.nm_free 0 0 n h] at hn
    contradiction
  exact Result.ex e ((Result.eqF (stays t e) m).conj fixed)

private theorem later {i x : M} (h : lt i x) : x ≠ i := fun e => lt_irrefl i (e ▸ h)

theorem zeroImages (room : Paired.Room d z j y) (h : Run d (Translate.emptyAt z) (localZero (high y)) C a b) :
    a = Translate.emptyAt z ∧ b = localZero (high y) := by
  have dp : Definable₄ (Zeros z y) := by
    unfold Definable₄ Zeros
    definable
  suffices w : Zeros z y d C a b from w room.1 room.2.1
  refine h.fold dp (fun _ _ => ⟨rfl,rfl⟩) ?_
  intro i D a b t k r w prev _ _ _ _ p q hz hy
  have iz : lt i z := Classical.byContradiction fun n => hz (lt_succ.mpr (le_of_not_lt n))
  have iy : lt i y := Classical.byContradiction fun n => hy (lt_succ.mpr (le_of_not_lt n))
  have g : lt (high i) (high y) := by
    unfold high
    rw [add_comm i,add_comm y]
    exact add_lt_add_left iy _
  obtain ⟨rfl,rfl⟩ := prev (fun e => lt_irrefl _ (lt_trans e iz))
    (fun e => lt_irrefl _ (lt_trans e iy))
  exact ⟨zeroSource (stays t (later iz)) (later (lt_trans iz (lt_succ_self z))) _ p,
    zeroTarget (stays t (later g)) (Slots.outside i).1 _ q⟩

theorem zeroOpened (room : Paired.Room d z j y)
    (h : Run d (Translate.emptyAt z) (localZero (high y)) C a b)
    (p : Shift z t a u) (q : Shift (high y) t b v) : Pad.Both u v := by
  obtain ⟨rfl,rfl⟩ := zeroImages room h
  have step := lt_succ_self z
  have st : lt (S z) t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) p.view.1
  have ne : num 0 ≠ t := fun e => not_lt_zero (S z) (e.symm ▸ st)
  have m : Source.Change z t z t := .inl ⟨rfl,rfl⟩
  have n : Source.Change (high y) t (high y) t := .inl ⟨rfl,rfl⟩
  rw [zeroSource m (later step) _ p,zeroTarget n (Slots.outside y).1 _ q]
  exact Slots.zero ne (later st).symm

theorem zeroView (room : Paired.Room d z j y)
    (h : Run d (Translate.emptyAt z) (localZero (high y)) C a b)
    (p : Shift z t a u) (q : Shift (high y) t b v) : MatrixEnv.Bi C u v := by
  have both := zeroOpened room h p q
  have lift {x y : M} (g : Implies x y) : Under C x y := by
    have w := Syntax.imp g.1 g.2.1
    exact ⟨h.context,w,(Local.discharge h.context (.leaf w g.2.2)).closed⟩
  exact ⟨lift both.1,lift both.2⟩

#check zeroView
#print axioms zeroView
end LTF.B.FromTape.Witness.Walk
