import LTF.TOP3.Unique

/-!
# Shift at fixed templates on the actual table witnesses

An inhabited assignment belongs to the lower level because it occurs
in the source table of a reflexive atom. At width zero the original
graph can itself serve as the target assignment. Only the two fixed
templates below must be respected by the shift on lower parameters.
-/
namespace LTF.TOP3
open LTF.B.ArithGraph (Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Agree Node)
open LTF.TOP2 (Language FullTable)

variable {α : Type} {r : α → α → Prop}
  {n e V W F S T : α} {lo : α → Prop} {h : α → α}

structure ShiftRows (r : α → α → Prop) (lo : α → Prop) (h : α → α) : Prop where
  table : ∀ n a F U, lo n → lo a → lo F → lo U →
    FullTable r n a F U → FullTable r (h n) (h a) (h F) (h U)
  read : ∀ s i x, lo s → lo i → lo x → (Entry r s i x ↔ Entry r (h s) (h i) (h x))

def Down (r : α → α → Prop) (lo : α → Prop) :=
  ∀ x y, lo y → r x y → lo x

theorem assignmentLow {i s : α} (down : Down r lo) (low : lo S)
    (src : FullTable r n V F S) (hs : Maps r s n V)
    (hi : r i n) (code : ∃ p, Node r 0 p i i) : lo s ∧ ∃ p, Entry r S p s := by
  obtain ⟨p,hp⟩ := code
  obtain ⟨x,hx,_⟩ := hs.1.2 i hi
  have entry : Entry r S p s := ((src.2 s hs).1 i i p ⟨hi,hi,hp⟩).mpr
    ⟨x,x,hx,hx,rfl⟩
  refine ⟨?_,p,entry⟩
  obtain ⟨w,hw,u,v,_,hv,pair⟩ := entry
  exact down s v (down v w (down w S low hw) ((pair v).mpr (.inr rfl)))
    ((hv s).mpr (.inr rfl))

private theorem emptyWidth (lang : Language r n F) (empty : ∀ i, ¬ r i n) :
    Agree r e n V W F S T := by
  have small := TOP2.language_empty (r := r) (n := n) (F := n) empty empty
  intro s hs
  have dst : Maps r s n W := ⟨hs.1,fun i _ hx =>
    (empty i (TOP2.Update.in_domain hs.1 hx)).elim⟩
  exact ⟨s,dst,fun i hi => (empty i hi).elim,
    fun p hp => (empty p ((lang.same small p).mp hp)).elim⟩

/-- The shift requires neither a tuple collector nor movement of an
arbitrary internal formula code. All such codes are fixed in the base. -/
theorem shiftAt (ext : TOP2.Update.SetExt r)
    (row : CommonRow r F (h S) T) (refl : ∀ i, ∃ p, Node r 0 p i i)
    (tr : ShiftRows r lo h) (dl : Down r lo)
    (ln : lo n) (lf : lo F) (fixn : h n = n) (fixF : h F = F)
    (names : ∀ j, r j n → h j = j) (codes : ∀ p, r p F → h p = p)
    (lv : lo V) (ls : lo S) (move : h V = W)
    (act : ∀ x, r x V → Entry r e x (h x))
    (lang : Language r n F) (src : FullTable r n V F S) (dst : FullTable r n W F T) :
    Agree r e n V W F S T := by
  by_cases full : ∃ i, r i n
  · obtain ⟨i,hi⟩ := full
    have shifted := tr.table n V F S ln lv lf ls src
    rw [fixn,move,fixF] at shifted
    have equal := tableUnique ext lang shifted dst row
    intro s hs
    obtain ⟨low,q,hq⟩ := assignmentLow dl ls src hs hi (refl i)
    have eqn (p : α) (hp : r p F) : Entry r S p s ↔ Entry r T p (h s) := by
      have bp := dl p F lf hp
      have read := tr.read S p s ls bp low
      rw [equal,codes p hp] at read
      exact read
    have maps := (dst.typed ((eqn q (src.typed hq).1).mp hq)).2
    refine ⟨h s,maps,?_,eqn⟩
    intro j hj
    have bj := dl j n ln hj
    obtain ⟨x,hx,_⟩ := hs.1.2 j hj
    have xv := hs.2 j x hx
    have read := (tr.read s j x low bj (dl x V lv xv)).mp hx
    rw [names j hj] at read
    exact ⟨x,h x,hx,read,act x xv⟩
  · exact emptyWidth lang (fun i hi => full ⟨i,hi⟩)

#print axioms assignmentLow
#print axioms shiftAt
end LTF.TOP3
