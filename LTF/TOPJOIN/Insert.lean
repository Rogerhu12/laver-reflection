import LTF.TOPJOIN.ReadBundle
import LTF.TOPJOIN.SeedDef

/-! Install the three new names reserved by one graph event.
No earlier input or protected observation is changed. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}
variable {a₀ a₁ a₂ i₀ i₁ i₂ : M}
variable {B : Test (fieldFrame L (finite g p) d)}

structure Inserted (w o : Site L (finite g p) d) (i a₀ a₁ a₂ : M) : Prop where
  same : o.src = w.src
  col : o.point.col = w.point.col
  slot₀ : SlotAt o (slotA i) a₀
  slot₁ : SlotAt o (slotB i) a₁
  slot₂ : SlotAt o (slotC i) a₂
  earlier : ∀ {j x}, lt j i → SlotAt w j x → SlotAt o j x

theorem insertThree (width : le (pair (num 20) k) d) (hi : lt i k)
    (init : Seed R w) (step : Pinned.Step n w last) (ok : B w)
    (free : ∀ x, CoreSlot i x → Keeps B x)
    (u : (slots g p).ok (w.point.col (num 0)) a₀)
    (v : (slots g p).ok (w.point.col (num 0)) a₁)
    (t : (slots g p).ok (w.point.col (num 0)) a₂) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Seed R y ∧ Inserted w y i a₀ a₁ a₂ := by
  have small {m : Nat} (a : m < 20) := lt_of_lt_of_le (pair_lt_pair (num_lt.mpr a) hi) width
  have one : CoreSlot i (slotA i) := .inr (.inl rfl)
  have two : CoreSlot i (slotB i) := .inr (.inr (.inl rfl))
  have three : CoreSlot i (slotC i) := .inr (.inr (.inr rfl))
  have keep {x} (q : CoreSlot i x) : Keeps (startup R d) x :=
    keepSeed R d (AnySlot.spare (i := i) (.inl q))
  obtain ⟨y₀,k₀,m₀⟩ := putSlot w (small (by decide : 7 < 20)) u
  obtain ⟨v₀,e₀⟩ := putLater k₀ step
  rw [k₀.2.2.1] at v t
  obtain ⟨y₁,k₁,m₁⟩ := putSlot y₀ (small (by decide : 8 < 20)) v
  obtain ⟨v₁,e₁⟩ := putLater k₁ e₀
  rw [k₁.2.2.1] at t
  obtain ⟨y₂,k₂,m₂⟩ := putSlot y₁ (small (by decide : 9 < 20)) t
  obtain ⟨v₂,e₂⟩ := putLater k₂ e₁
  refine ⟨y₂,v₂,e₂,free _ three k₂ (free _ two k₁ (free _ one k₀ ok)),
    keep three k₂ (keep two k₁ (keep one k₀ init)),?_,?_,?_,?_,m₂,?_⟩
  · rw [← k₂.1,← k₁.1,← k₀.1]
  · rw [← k₂.2.2.1,← k₁.2.2.1,← k₀.2.2.1]
  · exact (m₀.other k₁ (differentTag (by decide) _ _)).other k₂ (differentTag (by decide) _ _)
  · exact m₁.other k₂ (differentTag (by decide) _ _)
  intro j x h a
  have ne (q : M) : j ≠ pair q i := by
    intro f
    have t := lt_trans h (snd_lt_pair q i)
    rw [f] at t
    exact lt_irrefl _ t
  exact ((a.other k₀ (ne _)).other k₁ (ne _)).other k₂ (ne _)

#print axioms insertThree
end LTF.TOPJOIN
