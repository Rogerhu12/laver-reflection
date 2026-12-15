import LTF.TOP3.RelativeMember
import LTF.TOP3.NameWidth
import LTF.TOP3.OrbitCoordinate

/-! Observations of finite membership chains. A requested length
below the local numeral cutoff can be checked at the same height
even if some witnesses were initially found at a higher one. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

structure Look (P : Slots T h M) (raw : M → M → M → Prop) where
  test : M → M → M → Prop
  graph : Definable₄ (fun u x n (_ : M) => test u x n)
  zero : ∀ {u x}, P.ok u x → test u x (num 0)
  step : ∀ {u x n}, P.ok u x → (test u x (S n) ↔ ∃ y, raw u y x ∧ test u y n)
  move : ∀ {u x n j}, P.ok u x → Row T h j → lt (T.action j u) s →
    test u x n → test (T.action j u) (P.push j x) n
  up : ∀ {u v x n}, P.ok u x → le u v → lt v s → test u x n → test v x n
  down : ∀ {u v x n}, P.ok u x → le u v → lt v s → Fits u n → test v x n → test u x n

namespace Look
variable (A : Look P raw)

def absent (A : Look P raw) (u x n : M) :=
  ∀ j, Row T h j → lt (T.action j u) s → ¬ A.test (T.action j u) (P.push j x) n

def gap (A : Look P raw) (u x y : M) :=
  ∃ n, Fits u n ∧ A.test u x n ∧ A.absent u y n

theorem noHit (o : P.ok u x) (m : lt u s) (b : le h u)
    (k : A.absent u x n) : ¬ A.test u x n := by
  have q := T.atZero (le_of_lt m)
  have t := k _ (Row.zero T (le_trans b (le_of_lt m))) (by rw [q]; exact m)
  rwa [P.unit o,q] at t

theorem absentMove (o : P.ok u x) (w : Row T h j)
    (d : A.absent u x n) : A.absent (T.action j u) (P.push j x) n := by
  intro q r m t
  obtain ⟨k,e⟩ := compose T q j
  have l : lt (T.action k u) s := by rw [e.action]; exact m
  apply d k (e.row r w) l
  rw [e.action,← P.mul o r w e l]
  exact t

theorem absentUp (o : P.ok u x) (l : le u v) (m : lt v s) (f : Fits u n)
    (d : A.absent u x n) : A.absent v x n := by
  intro j w q t
  have z : le (T.action j u) (T.action j v) := T.act_mono l
  have b := lt_of_le_of_lt z q
  apply d j w b
  exact A.down (P.valid o w b) z q (f.mono (T.act_ge (le_trans l (le_of_lt m)) _)) t

theorem gapMove (o : P.ok u x) (p : P.ok u y) (k : lt u s) (w : Row T h j)
    (l : lt (T.action j u) s) (d : A.gap u x y) :
    A.gap (T.action j u) (P.push j x) (P.push j y) := by
  obtain ⟨n,f,t,q⟩ := d
  exact ⟨n,f.mono (T.act_ge (le_of_lt k) _),A.move o w l t,A.absentMove p w q⟩

theorem gapUp (o : P.ok u x) (p : P.ok u y) (l : le u v) (m : lt v s)
    (d : A.gap u x y) : A.gap v x y := by
  obtain ⟨n,f,t,q⟩ := d
  exact ⟨n,f.mono l,A.up o l m t,A.absentUp p l m f q⟩

def diff (A : Look P raw) : Relation P (num 0) where
  holds d C := A.gap (C (num 0)) d.1 d.2 ∨ A.gap (C (num 0)) d.2 d.1
  move f o w m p := p.imp (A.gapMove o.1 o.2 f.top w m) (A.gapMove o.2 o.1 f.top w m)
  raise _ g o _ b p := p.imp (A.gapUp o.1 o.2 b g.top) (A.gapUp o.2 o.1 b g.top)

abbrev initial (A : Look P raw) := A.diff.deny

#print axioms diff
end Look
end LTF.TOP3.Command.Relative
