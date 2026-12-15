import LTF.DESCENT.DigitPin

/-! Write the five initial names without shortening the remaining trial. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

variable {K : Kit L g p}

private def late (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) : Test (fieldFrame L (finite g p) d) where
  holds w := lt (num 3) w.point.time
  stable e a := Pinned.Step.past e a
  cov e a := by rw [Pinned.Move.time e]; exact a

private theorem initialKeep (a : Initial w)
    (e : Pinned.alter (Env.edit (finite g p) d) (graphSlot i) w o) : Initial o := by
  have ne (u : Nat) (low : u < 15) : pair (num u) (num 0) ≠ graphSlot i := by
    intro h
    have l := lt_of_lt_of_le (num_lt.mpr low) (le_add_right (num 15) i)
    exact distinct l (pair_inj h).1
  refine ⟨?_,At.keeps _ (ne 14 (by decide)) e a.2⟩
  rw [← e.2.2.1]
  exact Alias.change a.1 e.2.2.2 (ne 13 (by decide))

private theorem graphOther (K : Kit L g p)
    (a : SlotAt w (graphSlot i) (P.push w.src (K.name i)))
    (e : Pinned.alter (Env.edit (finite g p) d) (graphSlot j) w o)
    (l : lt i j) : SlotAt o (graphSlot i) (P.push o.src (K.name i)) := by
  rw [← e.1]
  apply a.other e
  intro eq
  exact distinct l (add_left_cancel (pair_inj eq).1)

private theorem addGraph (K : Kit L g p) (positive : lt (num 0) k)
    (width : le (pair (num 20) k) d) (free : ∀ x, AuxStart x → Keeps B x)
    (path : Pinned.Step n w o) (time : lt (num 3) w.point.time) (ok : B w)
    (a : Initial w) (tag : le i (num 2)) :
    ∃ y z, Pinned.Step n y z ∧ Pinned.alter (Env.edit (finite g p) d) (graphSlot i) w y ∧
    B y ∧ Initial y ∧ lt (num 3) y.point.time ∧
    SlotAt y (graphSlot i) (P.push y.src (K.name i)) := by
  have q := graphStart tag
  have low : le (T.action w.src (S (ceiling L))) (w.point.col (num 0)) :=
    le_trans (T.act_mono K.low) (le_of_lt ((w.earlier time).before (zero_le _) (zero_le _)))
  have sm := w.point.front.bound (zero_le _)
  have small := (slots g p).valid (K.rep i).1 w.row (lt_of_le_of_lt low sm)
  obtain ⟨y,edit,t⟩ := putSlot w (startRoom width positive q) ((slots g p).extend small low sm)
  obtain ⟨z,tail⟩ := putLater edit path
  refine ⟨y,z,tail,edit,free _ q edit ok,initialKeep a edit,?_,?_⟩
  · rw [← edit.2.1]
    exact time
  rw [← edit.1]
  exact t

theorem start (K : Kit L g p) (base : lt (num 1) h) (positive : lt (num 0) k)
    (width : le (pair (num 20) k) d) (free : ∀ x, AuxStart x → Keeps B x)
    (path : Pinned.Step n w o) (time : lt (num 3) w.point.time) (ok : B w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Initial y ∧ Pin K y := by
  let U := B.both (late L g p d)
  have freeU (x : M) (a : AuxStart x) : Keeps U x := by
    intro w o e t
    refine ⟨free _ a e t.1,?_⟩
    change lt (num 3) o.point.time
    rw [← e.2.1]
    exact t.2
  have l : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  obtain ⟨u,v,t,⟨b,h⟩,a⟩ := startNumbers base positive width freeU path ⟨ok,time⟩
  obtain ⟨u₀,v₀,t₀,_,b₀,a₀,h₀,r₀⟩ := addGraph K positive width free t h b a (zero_le _)
  obtain ⟨u₁,v₁,t₁,e₁,b₁,a₁,h₁,r₁⟩ := addGraph K positive width free t₀ h₀ b₀ a₀ (le_of_lt l)
  obtain ⟨u₂,v₂,t₂,e₂,b₂,a₂,h₂,r₂⟩ := addGraph K positive width free t₁ h₁ b₁ a₁
    (le_refl (num 2))
  refine ⟨u₂,v₂,t₂,b₂,a₂,h₂,?_⟩
  intro i tag
  rcases tagCases tag with rfl|rfl|rfl
  · exact graphOther K (graphOther K r₀ e₁ zero_lt_one) e₂ zero_lt_two
  · exact graphOther K r₁ e₂ l
  exact r₂

#print axioms start
end LTF.DESCENT.Digit
