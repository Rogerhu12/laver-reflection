import LTF.TOP3.MatrixFollow
import LTF.TOP3.MatrixAbstraction
import LTF.TOP3.MatrixDigitMem
import LTF.TOP3.NamePattern
import LTF.TOP3.RelativeEarly
import LTF.TOP3.RelativeSucc

/-! Read literal raw entries and the first comparison guard. The
minimum is taken over the allowed challenges at the actual age. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}

open Syntax (peak)
open Names (omega holds succTest containsZero closedSucc naturalBody)
open Env (slots edit)
open Relative (Seen)
variable {w z w' z' : StateAt L (slots p d) K (S (peak d))}
  {g a₀ a₁ i₀ i₁ i₂ i₃ : M}

theorem trimHigh (hi : le (add R (S (S j))) H) : le (add R (S j)) H :=
  le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi

theorem omegaHere (p₁ : lt (num 1) h) (a : Front s h H C) :
    Ok s (C (num 0)) (omega M) :=
  ⟨a.bound (zero_le _),Names.omegaDepth (lt_of_lt_of_le p₁ a.start)⟩

theorem zeroHere (pos : lt (num 0) h) (a : Front s h H C) :
    Ok s (C (num 0)) (beta (num 0)) :=
  ⟨a.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos a.start)⟩

theorem okKeep (e : Trace L (S n) C D) (x₀ : Ok s (C (num 0)) x) :
    Ok s (D (num 0)) x :=
  have ge := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  ⟨e.stop.bound (zero_le _),x₀.2.mono ge ge⟩

theorem levelDenyUp (J : Scale L E A (S K)) (q : le k (S K)) (l : le m k)
    (seen : Seen L H C) (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (no : (J.level m).deny.holds (x,y) C) : (J.level k).deny.holds (x,y) C := by
  intro i row lim yes
  have t := ((seen.front (le_refl _)).cut (J.forbid q)).map lim
  have r := (seen.cut (le_refl _) (J.low q)).map row (t.bound (le_of_lt (lt_succ_self _)))
  have sm := t.bound (zero_le _)
  exact no i row (t.bound (Scale.incLe (spanLe l)))
    (J.restrict q l r (P.valid a row sm) (P.valid b row sm) yes)

structure Ground (w : StateAt L P K j) (i g : M) : Prop where
  link : Link (S (num 0)) j w.2.val i
  gate : Gate K (num 0) i g
  least : ∀ k, Gate K (num 0) i k → le g k

theorem Ground.stay {w z : StateAt L P K j} (m : Ground w i g) (h : w.2 = z.2) :
    Ground z i g :=
  ⟨by rw [← h]; exact m.link,m.gate,m.least⟩

theorem groundAt (w : StateAt L P K (S j)) : ∃ i g, Ground w i g := by
  obtain ⟨i,g,link,gate,min⟩ := floor (R := num 0) w
  have r := ((Stack.laws K (S j)).2.2.2.1 _ _ _ w.2.property w.2.property
    ((Stack.laws K (S j)).1 _ w.2.property)).1
  exact ⟨i,g,link,gate,fun k t => min w ⟨r,fun _ h => h⟩ i k link t⟩

theorem Ground.bound {w : StateAt L P K j} (m : Ground w i g) :
    le g K := Stack.liveZero.mp m.gate.live

theorem Ground.below {w : StateAt L P K (S j)} (m : Ground w i g) (a : Index w k) :
    le g k := by
  obtain ⟨q,h,v⟩ := firstGate (w := w) (Wire.succMono (zero_le _)) a
  rw [h.unique w.2.property m.link] at v
  exact m.least k v

variable (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
include book f

theorem Book.rawAt (l : lt (holds x y) d)
    (a : Loaded p w x u) (t : Loaded p w y i) (hit : raw (w.1.col (num 0)) u i) :
    Positive B v (holds x y) w := by
  obtain ⟨k,e⟩ := Stack.link (zero_le _) w.2.property
  have low := le_trans (indexBound (w := w) e) (le_of_lt (lt_succ_self _))
  exact (book.memHere (w := w) f l e a t).mpr
    (J.hit low (viewAt w (J.low low)) t.ok hit)

theorem Book.denyAt (l : lt (holds x y) d) (m : Ground w i₀ g)
    (a : Loaded p w x u) (t : Loaded p w y i)
    (bad : (J.mem g).deny.holds (u,i) w.1.col) :
    Negative B v (holds x y) w :=
  book.denyMem f l m.link a t (fun k gate =>
    noAtHigher J (le_trans (Stack.liveZero.mp gate.live) (le_of_lt (lt_succ_self _)))
      (m.least k gate) (viewAt w (le_refl _)) a.ok t.ok bad)

theorem Book.rejectAt (l : lt (equal x y) d) (m : Ground w i₀ g)
    (a : Loaded p w x u) (t : Loaded p w y i)
    (bad : (J.level (S g)).deny.holds (u,i) w.1.col) :
    Negative B v (equal x y) w :=
  book.denyEq f l m.link a t (fun k gate =>
    levelDenyUp J (Scale.incLe (Stack.liveZero.mp gate.live))
      (Scale.incLe (m.least k gate)) (viewAt w (le_refl _)) a.ok t.ok bad)

#print axioms Book.rawAt
#print axioms Book.denyAt
#print axioms Book.rejectAt
end LTF.TOP3.Command.Age.Matrix
