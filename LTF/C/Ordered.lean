import LTF.C.EntryCanon

/-!
# Injectivity of Kuratowski pairs

The singleton in one presentation is a member of the pair in the other
presentation. This determines the first coordinate. Each second coordinate
belongs to one of the two inner sets of the other presentation. If it is
not already the other second coordinate, it must be the common first one.
The argument covers repeated coordinates.
-/
namespace LTF.C.Hilbert.Ordered
open Formula
open Restriction (unordered)

def op (w i a : Nat) := ex 17 (ex 18 (conj (Restriction.unordered 17 i i 19)
  (conj (Restriction.unordered 18 i a 19) (Restriction.unordered w 17 18 19))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

private def branch (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def single (u : Seq Γ (imp (neg p) p)) : Seq Γ p :=
  Seq.raa (u.weak.mp Seq.top) Seq.top

private def move (e : Seq Γ (eq i j)) (u : Seq Γ p) (h : p.allowed i j = true) :
    Seq Γ (p.change i j) :=
  ((Seq.ax (.eqChange i j p h)).mp e).mp u

private def back (e : Seq Γ (eq i j)) (u : Seq Γ (p.change i j)) (h : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) h)).mp e)).mp u

private def left := conj (unordered 17 31 31 19)
  (conj (unordered 18 31 32 19) (unordered 30 17 18 19))
private def right := conj (unordered 20 33 33 19)
  (conj (unordered 21 33 34 19) (unordered 30 20 21 19))
private def ctx := [right,left]

/-- The first coordinate is in both inner sets, hence also in the
singleton singled out by the other presentation. -/
private def firstEq : Seq ctx (eq 31 33) := by
  have a : Seq ctx left := Seq.top.weak
  have b : Seq ctx right := Seq.top
  have l : Seq ctx (iff (mem 31 17) (imp (neg (eq 31 31)) (eq 31 31))) :=
    a.first.inst 31 (by decide)
  have r : Seq ctx (iff (mem 31 18) (imp (neg (eq 31 31)) (eq 31 32))) :=
    a.second.first.inst 31 (by decide)
  have x := l.second.mp (Seq.intro (Seq.ax (.refl 31)))
  have y := r.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 31)) Seq.top))
  have w : Seq ctx (iff (mem 20 30) (imp (neg (eq 20 20)) (eq 20 21))) :=
    b.second.second.inst 20 (by decide)
  have v : Seq ctx (iff (mem 20 30) (imp (neg (eq 20 17)) (eq 20 18))) :=
    a.second.second.inst 20 (by decide)
  have c := v.first.mp (w.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 20)) Seq.top)))
  have m : Seq ctx (mem 31 20) :=
    branch c (back (p:=mem 31 20) Seq.top x.weak rfl)
      (back (p:=mem 31 20) Seq.top y.weak rfl)
  have t : Seq ctx (iff (mem 31 20) (imp (neg (eq 31 33)) (eq 31 33))) :=
    b.first.inst 31 (by decide)
  exact single (t.first.mp m)

private def fromLeft : Seq ctx (imp (neg (eq 32 33)) (eq 32 34)) := by
  have a : Seq ctx left := Seq.top.weak
  have b : Seq ctx right := Seq.top
  have l : Seq ctx (iff (mem 32 18) (imp (neg (eq 32 31)) (eq 32 32))) :=
    a.second.first.inst 32 (by decide)
  have m := l.second.mp (Seq.intro (Seq.ax (.refl 32)))
  have w : Seq ctx (iff (mem 18 30) (imp (neg (eq 18 17)) (eq 18 18))) :=
    a.second.second.inst 18 (by decide)
  have v : Seq ctx (iff (mem 18 30) (imp (neg (eq 18 20)) (eq 18 21))) :=
    b.second.second.inst 18 (by decide)
  have c := v.first.mp (w.second.mp (Seq.intro (Seq.ax (.refl 18))))
  have x : Seq ctx (iff (mem 32 20) (imp (neg (eq 32 33)) (eq 32 33))) :=
    b.first.inst 32 (by decide)
  have y : Seq ctx (iff (mem 32 21) (imp (neg (eq 32 33)) (eq 32 34))) :=
    b.second.first.inst 32 (by decide)
  apply branch c
  · have u : Seq (eq 18 20::ctx) (mem 32 20) := move Seq.top m.weak rfl
    exact Seq.intro (Seq.boom (single (x.first.weak.mp u)).weak Seq.top)
  · have u : Seq (eq 18 21::ctx) (mem 32 21) := move Seq.top m.weak rfl
    exact y.first.weak.mp u

private def fromRight : Seq ctx (imp (neg (eq 34 31)) (eq 34 32)) := by
  have a : Seq ctx left := Seq.top.weak
  have b : Seq ctx right := Seq.top
  have l : Seq ctx (iff (mem 34 21) (imp (neg (eq 34 33)) (eq 34 34))) :=
    b.second.first.inst 34 (by decide)
  have m := l.second.mp (Seq.intro (Seq.ax (.refl 34)))
  have w : Seq ctx (iff (mem 21 30) (imp (neg (eq 21 20)) (eq 21 21))) :=
    b.second.second.inst 21 (by decide)
  have v : Seq ctx (iff (mem 21 30) (imp (neg (eq 21 17)) (eq 21 18))) :=
    a.second.second.inst 21 (by decide)
  have c := v.first.mp (w.second.mp (Seq.intro (Seq.ax (.refl 21))))
  have x : Seq ctx (iff (mem 34 17) (imp (neg (eq 34 31)) (eq 34 31))) :=
    a.first.inst 34 (by decide)
  have y : Seq ctx (iff (mem 34 18) (imp (neg (eq 34 31)) (eq 34 32))) :=
    a.second.first.inst 34 (by decide)
  apply branch c
  · have u : Seq (eq 21 17::ctx) (mem 34 17) := move Seq.top m.weak rfl
    exact Seq.intro (Seq.boom (single (x.first.weak.mp u)).weak Seq.top)
  · have u : Seq (eq 21 18::ctx) (mem 34 18) := move Seq.top m.weak rfl
    exact y.first.weak.mp u

private def secondEq : Seq ctx (eq 32 34) := by
  apply branch fromLeft _ Seq.top
  apply branch fromRight.weak
  · let Δ := eq 34 31 :: eq 32 33 :: ctx
    have e : Seq Δ (eq 34 33) := move firstEq.weak.weak (Seq.top : Seq Δ (eq 34 31)) rfl
    exact back (p:=eq 32 34) e Seq.top.weak rfl
  · exact back (p:=eq 32 34) (i:=34) (j:=32) Seq.top (Seq.ax (.refl 32)) rfl

private def compare : Tree (imp left (imp right (conj (eq 31 33) (eq 32 34)))) :=
  (Seq.pair firstEq secondEq).intro.intro.proof

/-- Both pair tests may use exactly the same bound variable names. -/
def inject : Tree (imp (op 30 31 32) (imp (op 30 33 34)
    (conj (eq 31 33) (eq 32 34)))) := by
  let Δ := [op 30 33 34, op 30 31 32]
  have l : Seq Δ (op 30 31 32) := Seq.top.weak
  have r : Seq Δ (op 30 33 34) := Seq.top
  have b : Seq Δ (ex 20 (ex 21 right)) := Alpha.convert r (by decide)
  have d : Seq Δ (conj (eq 31 33) (eq 32 34)) := by
    apply Seq.obtainEx l _ (fresh (by decide)) (by decide)
    have p : Seq (ex 18 left::Δ) (ex 18 left) := Seq.top
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak.weak _ (fresh (by decide)) (by decide)
    have q : Seq (ex 21 right::left::ex 18 left::Δ) (ex 21 right) := Seq.top
    apply Seq.obtainEx q _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree compare).mp Seq.top.weak.weak).mp Seq.top
  exact d.intro.intro.proof

end LTF.C.Hilbert.Ordered
