import LTF.UG3.Align
import LTF.UG3.MemberBridge

/-! Name the arguments of the inclusion and the actual elementary
    representative. Only the four indicated coordinates of each
    assignment are ever prescribed. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Relativize (rel)

def slots (a b c d : Nat) (i : Nat) :=
  if i = 31 then a else if i = 32 then b else if i = 33 then c else d

def entries (g a b c d u w x y : Nat) := conj (query g a u)
  (conj (query g b w) (conj (query g c x) (query g d y)))

def Channel (w q : Formula) (v r : Nat) (l h : Nat → Nat) := ∀ p, FourFree p →
  Rule (conj w q) (iff (realize v 1024 l p) (realize r 1024 h p))

def includeName := ((OpenB.elementary.change 5 92).change 4 91).change 3 30

def includeMap : Rule Geometry.inclusion includeName :=
  Alpha.sound 128 _ _ (by decide +kernel)

variable {w q p a b : Formula} {v r : Nat} {l h : Nat → Nat}

private def normalize (ok : FourFree p)
    (d : Rule (conj w q) (iff (realize v 1024 l p) (realize r 1024 h p)))
    (u t : Nat → Nat) (m : ∀ j, Three.Name j → l j = u j) (n : ∀ j, Three.Name j → h j = t j) :
    Rule (conj w q) (iff (realize v 1024 u p) (realize r 1024 t p)) := by
  have a := agreeAt (vals := l) (dst := u) p v 1024 (fun j hj => m j (allowedName ok hj))
  have b := agreeAt (vals := h) (dst := t) p r 1024 (fun j hj => n j (allowedName ok hj))
  rw [← a,← b]
  exact d

private def specializeSlot (x y : Nat) (hx : x < 1024) (hy : y < 1024)
    (d : Rule (conj w q) (iff (realize v 1024 l p) (realize r 1024 h p)))
    (ev : v ≠ x) (er : r ≠ x) (clear : w.occurs x = false)
    (ok : q.allowed x y = true) (out : Formula) (e : q.change x y = out) :
    Rule (conj w out)
      (iff (realize v 1024 (fun i => substAt x y (l i)) p)
        (realize r 1024 (fun i => substAt x y (h i)) p)) := by
  have a := vacant y clear
  have t := specializeAt x y hx hy d a.2 ok
  have b : substAt x y v = v := if_neg ev
  have c : substAt x y r = r := if_neg er
  rw [b,c,a.1,e] at t
  exact t

private def initial92 : Channel includeName (entries 92 31 32 33 34 41 42 43 44)
    30 91 input output := by
  intro p ok
  have a := specializeAt 5 92 (by decide) (by decide) (transfer p ok) (by decide +kernel) (by decide)
  have b := specializeAt 4 91 (by decide) (by decide) a (by decide +kernel) (by decide)
  have c := specializeAt 3 30 (by decide) (by decide) b (by decide +kernel) (by decide)
  exact normalize ok c input output (by intro j h; cases Three.slotCase j h <;> rfl)
    (by intro j h; cases Three.slotCase j h <;> rfl)

private def initial108 : Channel MapCells.renamed (entries 108 31 32 33 34 41 42 43 44)
    30 107 input output := by
  intro p ok
  have a := specializeAt 5 108 (by decide) (by decide) (transfer p ok) (by decide +kernel) (by decide)
  have b := specializeAt 4 107 (by decide) (by decide) a (by decide +kernel) (by decide)
  have c := specializeAt 3 30 (by decide) (by decide) b (by decide +kernel) (by decide)
  exact normalize ok c input output (by intro j h; cases Three.slotCase j h <;> rfl)
    (by intro j h; cases Three.slotCase j h <;> rfl)

def along : Channel includeName (entries 92 116 117 118 116 116 117 118 116)
    30 91 (slots 116 117 118 116) (slots 116 117 118 116) := by
  intro p ok
  have t0 := initial92 p ok
  have t1 := specializeSlot 31 116 (by decide) (by decide) t0 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 32 33 34 41 42 43 44) rfl
  have t2 := specializeSlot 32 117 (by decide) (by decide) t1 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 33 34 41 42 43 44) rfl
  have t3 := specializeSlot 33 118 (by decide) (by decide) t2 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 34 41 42 43 44) rfl
  have t4 := specializeSlot 34 116 (by decide) (by decide) t3 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 116 41 42 43 44) rfl
  have t5 := specializeSlot 41 116 (by decide) (by decide) t4 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 116 116 42 43 44) rfl
  have t6 := specializeSlot 42 117 (by decide) (by decide) t5 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 116 116 117 43 44) rfl
  have t7 := specializeSlot 43 118 (by decide) (by decide) t6 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 116 116 117 118 44) rfl
  have t8 := specializeSlot 44 116 (by decide) (by decide) t7 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 92 116 117 118 116 116 117 118 116) rfl
  exact normalize ok t8 _ _ (by intro j h; cases Three.slotCase j h <;> rfl)
    (by intro j h; cases Three.slotCase j h <;> rfl)

def dataOne : Channel MapCells.renamed (entries 108 116 37 119 116 35 36 39 35)
    30 107 (slots 116 37 119 116) (slots 35 36 39 35) := by
  intro p ok
  have t0 := initial108 p ok
  have t1 := specializeSlot 31 116 (by decide) (by decide) t0 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 32 33 34 41 42 43 44) rfl
  have t2 := specializeSlot 32 37 (by decide) (by decide) t1 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 33 34 41 42 43 44) rfl
  have t3 := specializeSlot 33 119 (by decide) (by decide) t2 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 34 41 42 43 44) rfl
  have t4 := specializeSlot 34 116 (by decide) (by decide) t3 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 116 41 42 43 44) rfl
  have t5 := specializeSlot 41 35 (by decide) (by decide) t4 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 116 35 42 43 44) rfl
  have t6 := specializeSlot 42 36 (by decide) (by decide) t5 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 116 35 36 43 44) rfl
  have t7 := specializeSlot 43 39 (by decide) (by decide) t6 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 116 35 36 39 44) rfl
  have t8 := specializeSlot 44 35 (by decide) (by decide) t7 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 37 119 116 35 36 39 35) rfl
  exact normalize ok t8 _ _ (by intro j h; cases Three.slotCase j h <;> rfl)
    (by intro j h; cases Three.slotCase j h <;> rfl)

def dataTwo : Channel MapCells.renamed (entries 108 116 117 118 119 35 40 33 39)
    30 107 (slots 116 117 118 119) (slots 35 40 33 39) := by
  intro p ok
  have t0 := initial108 p ok
  have t1 := specializeSlot 31 116 (by decide) (by decide) t0 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 32 33 34 41 42 43 44) rfl
  have t2 := specializeSlot 32 117 (by decide) (by decide) t1 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 33 34 41 42 43 44) rfl
  have t3 := specializeSlot 33 118 (by decide) (by decide) t2 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 34 41 42 43 44) rfl
  have t4 := specializeSlot 34 119 (by decide) (by decide) t3 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 119 41 42 43 44) rfl
  have t5 := specializeSlot 41 35 (by decide) (by decide) t4 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 119 35 42 43 44) rfl
  have t6 := specializeSlot 42 40 (by decide) (by decide) t5 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 119 35 40 43 44) rfl
  have t7 := specializeSlot 43 33 (by decide) (by decide) t6 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 119 35 40 33 44) rfl
  have t8 := specializeSlot 44 39 (by decide) (by decide) t7 (by decide) (by decide)
    (by decide +kernel) (by decide) (entries 108 116 117 118 119 35 40 33 39) rfl
  exact normalize ok t8 _ _ (by intro j h; cases Three.slotCase j h <;> rfl)
    (by intro j h; cases Three.slotCase j h <;> rfl)

def transmit (d : Channel w q v r l h) (hv : v < 1024) (hr : r < 1024)
    (p : Formula) (ok : FourFree p) (left : Aligned v l p a) (right : Aligned r h p b) :
    Rule (conj w q) (iff (rel v a) (rel r b)) := by
  have t : Seq [conj w q] (iff (realize v 1024 l p) (realize r 1024 h p)) := ⟨d p ok⟩
  have x := align hv left
  have y := align hr right
  exact (link (Seq.pair x.second.weak x.first.weak) (link t y.weak)).intro.proof

end LTF.UG3.Arity
