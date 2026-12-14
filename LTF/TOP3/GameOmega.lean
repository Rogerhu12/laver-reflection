import LTF.TOP3.GameRow

/-! T3-R. A failed test of inductive closure has a paid
counterexample. If a set omits a numeral and contains zero, a
failure occurs at an actual member. Conversely the one object omega
supplies a counterexample to the naturalness of any other label. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.B (Fm)
open LTF.B.Fm (setAt)
variable {M : Type} [Ops M] [IsPA M] {θ : Env M} {b k : M}

private def base := Fm.all 4 (.imp (B.emptyAt 4) (.mem 4 3))
private def next := Fm.all 4 (.imp (.mem 4 3)
  (.all 5 (.imp (B.succAt 4 5) (.mem 5 3))))
private def body := Fm.imp base (.imp next (.mem 0 3))

private theorem isEmpty (small : le (num 5) b) (e : θ 4 = beta (num 0)) :
    Game b θ (B.emptyAt 4) true := by
  intro f v h
  exact (renamedEmpty b small v f 4).1 ((h 4 (by decide)).trans e)

private theorem nonempty (small : le (num 5) b) (e : θ 4 ≠ beta (num 0)) :
    Game b θ (B.emptyAt 4) false := by
  intro f v h
  exact (renamedEmpty b small v f 4).2 (fun z => e ((h 4 (by decide)).symm.trans z))

private theorem isNext (e : θ 4 = beta k) (g : θ 5 = beta (S k)) :
    Game b θ (B.succAt 4 5) true := by
  intro f v h
  exact (renamedSucc b v f 4 5 ((h 4 (by decide)).trans e)).1
    ((h 5 (by decide)).trans g)

private theorem notNext (e : θ 4 = beta k) (g : θ 5 ≠ beta (S k)) :
    Game b θ (B.succAt 4 5) false := by
  intro f v h
  exact (renamedSucc b v f 4 5 ((h 4 (by decide)).trans e)).2
    (fun z => g ((h 5 (by decide)).symm.trans z))

private theorem omitZero (small : le (num 5) b) (no : ¬ rel (beta (num 0)) (θ 3)) :
    Game b θ base false := by
  apply Game.counter (x := beta (num 0)) (.inl (payZero small))
  refine Game.deny ?_ ?_
  · exact isEmpty small rfl
  · apply Game.notAtom
    exact no

private theorem omitNext (mem : rel (beta k) (θ 3)) (no : ¬ rel (beta (S k)) (θ 3)) :
    Game b θ next false := by
  have bound : lt (beta k).val (θ 3).val :=
    ((bottom (θ 3)).resolve_right (fun h => no (h _))) _ mem
  have initial : Paid b θ next (beta k) := Paid.slot 3 (by decide) (le_of_lt bound)
  apply Game.counter initial
  refine Game.deny ?_ ?_
  · apply Game.atom
    exact mem
  have p : Paid b (setAt θ 4 (beta k)) (.all 5 (.imp (B.succAt 4 5) (.mem 5 3)))
      (beta (S k)) := by
    refine .inr ⟨4,by decide,?_⟩
    rw [betaStep]
    exact le_refl _
  apply Game.counter p
  refine Game.deny ?_ ?_
  · exact isNext (k := k) rfl rfl
  · apply Game.notAtom
    exact no

private theorem trueBody (small : le (num 5) b) (h : θ 0 = beta k) :
    Game b θ body true := by
  by_cases hit : rel (θ 0) (θ 3)
  · exact Game.right (Game.right (Game.atom hit))
  by_cases zero : rel (beta (num 0)) (θ 3)
  · have gap : ∃ i, rel (beta i) (θ 3) ∧ ¬ rel (beta (S i)) (θ 3) := by
      apply Classical.byContradiction
      intro none
      apply hit
      rw [h]
      exact induction_on k (Omega.memDef (θ 3)) zero (fun i ih =>
        Classical.byContradiction fun bad => none ⟨i,ih,bad⟩)
    obtain ⟨i,mem,no⟩ := gap
    exact Game.right (Game.left (omitNext mem no))
  · exact Game.left (omitZero small zero)

private theorem allBase (small : le (num 5) b) (e : θ 3 = Omega.omegaObj (num 0)) :
    Game b θ base true := by
  apply Game.all
  intro z
  by_cases h : z = beta (num 0)
  · apply Game.right
    apply Game.atom
    change rel z (θ 3)
    rw [e,h]
    exact (Omega.omegaRow _).mpr ⟨_,rfl⟩
  · exact Game.left (nonempty small h)

private theorem allNext (e : θ 3 = Omega.omegaObj (num 0)) : Game b θ next true := by
  apply Game.all
  intro z
  by_cases h : rel z (θ 3)
  · apply Game.right
    apply Game.all
    intro v
    rw [e] at h
    obtain ⟨i,matchZ⟩ := (Omega.omegaRow _).mp h
    have hz : z = beta i := Subtype.ext matchZ
    by_cases r : v = beta (S i)
    · apply Game.right
      apply Game.atom
      change rel v (θ 3)
      rw [e,r]
      exact (Omega.omegaRow _).mpr ⟨_,rfl⟩
    · exact Game.left (notNext hz r)
  · exact Game.left (Game.notAtom h)

private theorem omegaPaid (small : le (num 5) b) :
    le (Omega.omegaObj (num 0)).val b := by
  have eq : (Omega.omegaObj (num 0 : M)).val = num 4 := by
    change Names.ord (num 1) (num 0) = _
    rw [Names.ord,mul_one,pair,mul_zero,← numeral 0,mul_one,← num_pow]
    <;> rfl
  rw [eq]
  exact le_trans (le_of_lt (num_lt.mpr (by decide))) small

theorem naturalGame (small : le (num 5) b) (θ : Env M) :
    ((∃ k, θ 0 = beta k) → Game b θ (B.X.natFm 0) true) ∧
    (¬ (∃ k, θ 0 = beta k) → Game b θ (B.X.natFm 0) false) := by
  change (((∃ k, θ 0 = beta k) → Game b θ (.all 3 body) true) ∧
    (¬ (∃ k, θ 0 = beta k) → Game b θ (.all 3 body) false))
  constructor
  · rintro ⟨k,hk⟩
    apply Game.all
    intro z
    exact trueBody small hk
  · intro no
    apply Game.counter (x := Omega.omegaObj (num 0)) (.inl (omegaPaid small))
    apply Game.deny (allBase small rfl)
    apply Game.deny (allNext rfl)
    apply Game.notAtom
    change ¬ rel (θ 0) (Omega.omegaObj (num 0))
    intro yes
    obtain ⟨k,hk⟩ := (Omega.omegaRow _).mp yes
    exact no ⟨k,Subtype.ext hk⟩

#print axioms naturalGame
end LTF.TOP3.Signs
