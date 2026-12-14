import LTF.RULES.MatrixOldNames
import LTF.TOP3.SeparationTrack

/-! Track a constructed name through the actual common extensions.
Only its original support successor and retained assignment slots are
needed. The unused full-height Edge is omitted from this Prefix. -/
namespace LTF.RULES.MatrixTracked
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R j i k n x y a q : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
  {base : Point L (Env.slots p d)}
  {w z : StateAt L (Env.slots p d) K j}

structure Follow (base : Point L (Env.slots p d)) (y k n a : M)
    (C : M → M) (q : M) : Prop where
  row : Row T h q
  fits : le (T.action q (S (base.col H))) (C (num 0))
  value : Env.At d b a k (P.push q y)
  kept : ∀ i, i ≠ k → i ≠ n → ∀ x, Env.At d b base.arg i x →
    Env.At d b a i (P.push q x)

def Tracked (base : Point L (Env.slots p d)) (y k n : M)
    (w : StateAt L (Env.slots p d) K j) :=
  ∃ q, Follow base y k n w.1.arg w.1.col q

private def trackingPrefix (old : P.ok (S (base.col H)) y) (room : lt (num 0) R)
    (k n : M) : Prefix (Env.slots p d) R where
  holds a C := ∃ q, Follow base y k n a C q
  move := by
    rintro C a r front valid row top ⟨q,track⟩
    change Env.Good P d b (C (num 0)) a at valid
    obtain ⟨v,composition⟩ := compose T r q
    have low := (front.map top).bound (zero_le _)
    have fits : le (T.action v (S (base.col H))) (image T r C (num 0)) := by
      rw [composition.action]
      exact T.act_mono track.fits
    have oldSmall := lt_of_le_of_lt fits low
    refine ⟨v,composition.row row track.row,fits,?_,?_⟩
    · rw [← P.mul old row track.row composition oldSmall]
      exact Env.moved p valid row low track.value
    intro i out arg x hit
    have bound : le (base.col (num 0)) (S (base.col H)) :=
      le_trans (base.front.mono (zero_le _) (le_refl _)) (le_of_lt (lt_succ_self _))
    have small := lt_of_le_of_lt (T.act_mono bound) oldSmall
    rw [← P.mul (Env.Good.ok base.valid hit) row track.row composition small]
    exact Env.moved p valid row low (track.kept i out arg x hit)
  raise := by
    rintro C D a front final valid eq high ⟨q,track⟩
    refine ⟨q,track.row,?_,track.value,track.kept⟩
    rw [← eq _ room]
    exact track.fits

theorem carried (old : P.ok (S (base.col H)) y)
    (room : lt (num 0) (add R j)) (reach : Further R w z)
    (track : Tracked base y k n w) : Tracked base y k n z :=
  reach.2 (trackingPrefix old room k n) track

theorem edited (track : Tracked base y k k w) (different : k ≠ n)
    (change : Update (Env.edit p d) n w z) : Tracked base y k n z := by
  obtain ⟨q,track⟩ := track
  refine ⟨q,track.row,?_,(change.1.2.2 k different _).mp track.value,?_⟩
  · rw [← change.1.2.1]
    exact track.fits
  intro i out arg x hit
  exact (change.1.2.2 i arg _).mp (track.kept i out out x hit)

theorem enter (old : P.ok (S (w.1.col H)) y)
    (step : (Space L (Env.slots p d) K j).Step (num 1) w z) (low : lt k d) :
    ∃ u, Update (Env.edit p d) k z u ∧ Tracked w.1 y k k u := by
  obtain ⟨u,change,q,track⟩ := Heredity.enter w.1 old step.1 k low
  exact ⟨(u,z.2),⟨change,rfl⟩,q,track.row,track.fits,track.value,track.kept⟩

#print axioms carried
#print axioms edited
#print axioms enter
end LTF.RULES.MatrixTracked
