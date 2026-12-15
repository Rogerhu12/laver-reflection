import LTF.TOP2.LanguagePowerFree
import LTF.TOP3.FullZF

/-!
# Positive open tests of two matching labels

First put the two new labels on the old tape. The graded equality
laws compare that pair with the old labels. The syntax argument for
free slots then permits the rest of the tape to change arbitrarily.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

private theorem readSame (xw : Env.At d b w.arg j x) (xu : Env.At d b u.arg j x) :
    ∀ t, Env.At d b w.arg j t ↔ Env.At d b u.arg j t := by
  intro t
  constructor
  · intro h
    rw [Env.Good.unique w.valid h xw]
    exact xu
  intro h
  rw [Env.Good.unique u.valid h xu]
  exact xw

theorem binary (tbl : Certified c g p v d) (high : lt d H)
    (f : LTF.B.Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (ok : WF r) (low : lt r d)
    (a₀ : Env.At d b w.arg (num 0) x) (a₁ : Env.At d b w.arg (num 1) i)
    (b₀ : Env.At d b u.arg (num 0) y) (b₁ : Env.At d b u.arg (num 1) k)
    (e₀ : Full p raw (w.col (num 0)) x y) (e₁ : Full p raw (w.col (num 0)) i k)
    (same : w.col = u.col) (time : w.time = u.time)
    (yes : (verdict c g p v high r).pos w) : (verdict c g p v high r).pos u := by
  have ay : (slots g p).ok (w.col (num 0)) y := by
    rw [same]
    exact Env.Good.ok u.valid b₀
  have ak : (slots g p).ok (w.col (num 0)) k := by
    rw [same]
    exact Env.Good.ok u.valid b₁
  obtain ⟨e,g₀,o₀,t₀⟩ := Env.install (finite g p) w.valid b₀.1 ay
  obtain ⟨h,g₁,o₁,t₁⟩ := Env.install (finite g p) g₀ b₁.1 ak
  let z : Assign c g p d := ⟨w.col,w.time,h,w.bound,w.src,w.front,g₁⟩
  have atY : Env.At d b z.arg (num 0) y :=
    (o₁ _ (fun e => (by decide : (0 : Nat) ≠ 1) (num_inj.mp e)) _).mp t₀
  have rel : ∀ j c e, Env.At d b w.arg j c → Env.At d b z.arg j e →
      Full p raw (w.col (num 0)) c e := by
    intro j c e left right
    by_cases l : j = num 0
    · subst j
      rw [Env.Good.unique w.valid left a₀,Env.Good.unique z.valid right atY]
      exact e₀
    by_cases m : j = num 1
    · subst j
      rw [Env.Good.unique w.valid left a₁,Env.Good.unique z.valid right t₁]
      exact e₁
    have prev : Env.At d b w.arg j e := (o₀ j l _).mpr ((o₁ j m _).mpr right)
    rw [Env.Good.unique w.valid left prev]
    exact fullSelf g p (oldOk g (Env.Good.ok w.valid prev))
  have pos := (Env.Square.align (α := alphabet c g p) tbl high low ok w z rfl rfl rel).1.mp yes
  refine (Charge.Binary.agree (p := finite g p) tbl high
    (Env.Square.lookup (α := alphabet c g p) tbl) f code low z u time same ?_).mp pos
  intro j openAt
  by_cases a : j = 0
  · subst j
    exact readSame (w := z) (u := u) atY b₀
  by_cases b : j = 1
  · subst j
    exact readSame (w := z) (u := u) t₁ b₁
  rw [free j (by omega)] at openAt
  contradiction

#print axioms binary
end LTF.TOP3.Command.Heredity.Expiry.Power
