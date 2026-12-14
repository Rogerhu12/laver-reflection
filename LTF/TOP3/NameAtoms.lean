import LTF.TOP3.NameWorld

/-! Literal signs are decided already at the current world. The
negative direction uses reflection along every available row, not
the failure of the corresponding positive command alone. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j u : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

def holds (i k : M) := LTF.H.pack 1 [i,k]

private theorem readEq {r : M} (g : written L p v d) (hc : lt (equal i k) d)
    (f : Active L (domain T p d) (depth (equal i k)) r j u)
    (a : Env.At d (cap T p) u i x) (b : Env.At d (cap T p) u k y) :
    Pos v (equal i k) (addr r j u) ↔ x = y := by
  rw [Env.eqAt g hc f]
  have ok : Env.Good (slots T p) d (cap T p) (T.action j (L.col r (num 0))) u := f.2.2.2
  exact ⟨fun ⟨_,l,r⟩ => (ok.unique a l).trans (ok.unique r b),
    fun e => ⟨x,a,by rw [e]; exact b⟩⟩

private theorem readMem {r : M} (g : written L p v d) (hc : lt (holds i k) d)
    (f : Active L (domain T p d) (depth (holds i k)) r j u)
    (a : Env.At d (cap T p) u i x) (b : Env.At d (cap T p) u k y) :
    Pos v (holds i k) (addr r j u) ↔ mem x y := by
  unfold holds at *
  rw [Env.memAt g hc f]
  have ok : Env.Good (slots T p) d (cap T p) (T.action j (L.col r (num 0))) u := f.2.2.2
  constructor
  · rintro ⟨z,w,l,r,t⟩
    rw [ok.unique a l,ok.unique b r]
    exact t
  exact fun t => ⟨x,y,a,b,t⟩

variable {w : World L p d} (g : written L p v d) (hd : lt d H)
include g hd

theorem eqYes (hc : lt (equal i k) d) (a : Load w i x) (b : Load w k y)
    (r : x = y) : (signs L p v hd (equal i k)).pos w := by
  obtain ⟨j,row,src⟩ := w.src
  have f := w.active (le_of_lt (affordable hd hc)) row src
  exact (g.pos hd hc w row src).mpr ((readEq g hc f a b).mpr r)

theorem memYes (hc : lt (holds i k) d) (a : Load w i x) (b : Load w k y)
    (r : mem x y) : (signs L p v hd (holds i k)).pos w := by
  obtain ⟨j,row,src⟩ := w.src
  have f := w.active (le_of_lt (affordable hd hc)) row src
  exact (g.pos hd hc w row src).mpr ((readMem g hc f a b).mpr r)

theorem eqNo (hc : lt (equal i k) d) (a : Load w i x) (b : Load w k y)
    (r : x ≠ y) : (signs L p v hd (equal i k)).neg w := by
  obtain ⟨j,row,src⟩ := w.src
  have low := succ_le_of_lt (affordable hd hc)
  have f := w.active low row src
  apply (g.negative hd hc w row src).mpr
  apply (g.negBy hd hc f).mpr
  intro q hq k' comp m hit
  rw [comp.action] at m
  have af := (f.move low hq m comp).cut low (le_of_lt (lt_succ_self _))
  have k₀ : lt (T.action q (w.col (num 0))) s := by
    rw [src]
    exact ((f.front low).map m).bound (zero_le _)
  have eq := (readEq g hc af (Env.moved (finite T p) (proper w) hq k₀ a)
    (Env.moved (finite T p) (proper w) hq k₀ b)).mp hit
  exact r ((respects p a.ok b.ok hq k₀).1.mpr eq)

theorem memNo (hc : lt (holds i k) d) (a : Load w i x) (b : Load w k y)
    (r : ¬ mem x y) : (signs L p v hd (holds i k)).neg w := by
  obtain ⟨j,row,src⟩ := w.src
  have low := succ_le_of_lt (affordable hd hc)
  have f := w.active low row src
  apply (g.negative hd hc w row src).mpr
  apply (g.negBy hd hc f).mpr
  intro q hq k' comp m hit
  rw [comp.action] at m
  have af := (f.move low hq m comp).cut low (le_of_lt (lt_succ_self _))
  have k₀ : lt (T.action q (w.col (num 0))) s := by
    rw [src]
    exact ((f.front low).map m).bound (zero_le _)
  have eq := (readMem g hc af (Env.moved (finite T p) (proper w) hq k₀ a)
    (Env.moved (finite T p) (proper w) hq k₀ b)).mp hit
  exact r ((respects p a.ok b.ok hq k₀).2.mpr eq)

#print axioms eqNo
#print axioms memNo
end LTF.TOP3.Command.Names
