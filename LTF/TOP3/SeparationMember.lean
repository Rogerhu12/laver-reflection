import LTF.TOP3.SeparationName

/-! The negative membership command excludes each positive answer
at a row whose second successor coordinate is unsaturated. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable (g : Good L (Env.edit p d) (Env.atom L d b raw) v d)
include g

private theorem actualMem {a f : M} (hc : lt (holds i k) d)
    (f₀ : Active L (Env.slots p d) (depth (holds i k)) a j f)
    (r : Env.At d b f i x) (s' : Env.At d b f k y) :
    Pos v (holds i k) (addr a j f) ↔ raw (T.action j (L.col a (num 0))) x y := by
  unfold holds at *
  rw [Env.memAt g hc f₀]
  have o : Env.Good P d b (T.action j (L.col a (num 0))) f := f₀.2.2.2
  constructor
  · rintro ⟨a',b',a,b,z⟩
    rw [o.unique r a,o.unique s' b]
    exact z
  exact fun h => ⟨_,_,r,s',h⟩

theorem positiveMem (hi : lt d H) (hc : lt (holds i k) d)
    (m : Env.At d b w.arg i x) (n : Env.At d b w.arg k y) :
    (tests L (Env.slots p d) v hi (holds i k)).pos w ↔ raw (w.col (num 0)) x y := by
  obtain ⟨j,row,src⟩ := w.src
  have e := w.active (le_of_lt (affordable hi hc)) row src
  rw [g.pos hi hc w row src,actualMem g hc e m n,src] <;> rfl

theorem negativeMem (hi : lt d H) (hc : lt (holds i k) d)
    (m : Env.At d b w.arg i x) (n : Env.At d b w.arg k y)
    (no : (tests L (Env.slots p d) v hi (holds i k)).neg w)
    (hit : Reply P raw w.col x y) : False := by
  obtain ⟨q,hq,small,yes⟩ := hit
  obtain ⟨j,row,src⟩ := w.src
  obtain ⟨k',eq⟩ := compose T q j
  have low := succ_le_of_lt (affordable hi hc)
  have f := w.active low row src
  have a := (g.negative hi hc w row src).mp no
  have r := (g.negBy hi hc f).mp a
  have height : S (depth (holds i k)) = num (2 : Nat) := by
    rw [holds,depthMem,numeral 1]
  rw [src,← height] at small
  have u := (f.move low hq small eq).cut low (le_of_lt (lt_succ_self _))
  have lim : lt (T.action q (w.col (num 0))) s := by
    rw [src]
    exact ((f.front low).map small).bound (zero_le _)
  apply r q hq k' eq (by rw [eq.action]; exact small)
  apply (actualMem g hc u (Env.moved p w.valid hq lim m) (Env.moved p w.valid hq lim n)).mpr
  rw [eq.action]
  rw [src] at yes
  exact yes

#print axioms negativeMem
end LTF.TOP3.Command.Heredity
