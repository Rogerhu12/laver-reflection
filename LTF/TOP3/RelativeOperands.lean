import LTF.TOP3.RelativeShell

/-! The first three lifts cover unordered pairs of numerals, ordered
pairs and canonical finite recursion tables. The comparison of two
arbitrary mixed labels is never replaced by literal identity. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

open Names (Ok Depth beta omega Pairing)
open Heredity (Original)
variable {rank : M → M} {B : M → Prop}

open Names.Recursion (TableOf)
variable {op : M → M}

theorem orderedShell (a : B x) (b : B y) (p : LTF.G.OP H6.Names.mem x y z) :
    Shell (Shell B) z := by
  obtain ⟨u,v,d,e,q⟩ := p
  exact Shell.pair (Shell.pair a a d) (Shell.pair a b e) q

theorem tableShell (p : TableOf op k x) : Shell (Shell (Shell Numbers)) x := by
  constructor
  · intro u d
    exact Names.graphBounded d (p.1 _ (zero_le _))
  intro z t
  obtain ⟨i,_,q⟩ := p.2 z t
  exact orderedShell (B := Numbers) ⟨i,rfl⟩ ⟨op i,rfl⟩ q

namespace Rigid
variable {J : Scale L R A m}

theorem ordered (J : Scale L R A m) (o : Original P raw rank)
    (pos : lt (num 0) h) (d : le i m) (low : le (num 2) i) :
    Rigid J i (Shell (Shell Numbers)) := by
  rw [numeral 1,numeral 0] at low
  have hi := le_trans low d
  have h := le_of_lt (lt_of_lt_of_le (lt_succ_self _) hi)
  have r := (numbers J o pos (zero_le _)).shell o pos h
  exact (r.shell o pos hi).higher d low o

theorem tables (J : Scale L R A m) (o : Original P raw rank)
    (pos : lt (num 0) h) (d : le i m) (low : le (num 3) i) :
    Rigid J i (Shell (Shell (Shell Numbers))) := by
  rw [numeral 2] at low
  have hi := le_trans low d
  have r := ordered J o pos (le_of_lt (lt_of_lt_of_le (lt_succ_self _) hi)) (le_refl _)
  exact (r.shell o pos hi).higher d low o

theorem member (o : Original P raw rank) (r : Rigid J i B)
    (f : Seen L (spanSize i) C) (a : Ok s (C (num 0)) x)
    (b : Ok s (C (num 0)) y) (x' : B x) (y' : Shell B y)
    (d : (J.mem i).holds (x,y) C) : H6.Names.mem x y := by
  obtain ⟨z,t,k⟩ := d
  obtain ⟨z',e⟩ := (o.entry b z).mp t
  have w := r.literal f a z' x' (y'.child e) k
  exact w.symm ▸ e

theorem read (J : Scale L R A m) (o : Original P raw rank)
    (pos : lt (num 0) h) (d : le i m) (low : le (num 2) i)
    (f : Seen L (spanSize i) C) (a : Ok s (C (num 0)) x)
    (b : Ok s (C (num 0)) y) (g : TableOf op k y)
    (p : LTF.G.OP H6.Names.mem (beta n) (beta j) x)
    (t : (J.mem i).holds (x,y) C) : j = op n := by
  have e := (ordered J o pos d low).member o f a b
    (orderedShell (B := Numbers) ⟨n,rfl⟩ ⟨j,rfl⟩ p) (tableShell g) t
  exact (H6.Names.ord_inj (g.read ⟨x,e,p⟩)).2

theorem inverse (o : Original P raw rank) (r : Rigid J i B)
    (e : Trace L (S (S n)) C D) (d : le i m)
    (z' : P.ok (C (num 0)) z)
    (a : Ok s (C (num 0)) x) (b : Ok s (C (num 0)) y)
    (x' : B x) (y' : Shell B y) (p : (J.level i).holds (z,x) C)
    (t : (J.mem i).holds (z,y) C) : H6.Names.mem x y := by
  obtain ⟨v,q,h⟩ := t
  obtain ⟨u,k⟩ := (o.entry b v).mp q
  have eq := r.unique o d e z' a u x' (y'.child k) p h
  exact eq.symm ▸ k

#print axioms tables
#print axioms read
#print axioms inverse
end Rigid
end LTF.TOP3.Command.Relative
