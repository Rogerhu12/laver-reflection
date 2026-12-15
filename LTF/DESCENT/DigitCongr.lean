import LTF.DESCENT.DigitPiece

/-! Equality of both inputs implies equality of the named doubletons
in every future comparison. Hence the same holds for ordered pairs. -/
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

variable {x' y' z' : M}

private theorem twoForward (g : Graded P raw rank s)
    (a : Graph.Two p raw u x y z) (b : Graph.Two p raw u x' y' z')
    (e : Full p raw u x x') (f : Full p raw u y y') (ok : P.ok u z)
    (i : M) (hit : raw u i z) : presentIn p raw u i z' := by
  apply (b i).mpr
  rcases (a i).mp (presentRaw g ok hit) with q|q
  · exact .inl (Full.chain g q e)
  exact .inr (Full.chain g q f)

theorem doubleFull (a : Graph.Double g p u x y z) (b : Graph.Double g p u x' y' z')
    (e : Full p raw u x x') (f : Full p raw u y y') : Full p raw u z z' := by
  have ok := oldOk g a.2.2.1
  have ok' := oldOk g b.2.2.1
  refine introduceFull g ⟨e.unpack.1,ok,ok',?_⟩
  intro j v row l t
  have live := lt_of_le_of_lt l t
  have left := a.2.2.2 j v row l t
  have right := b.2.2.2 j v row l t
  have ex := Full.raise g (Full.act g e row live) l t
  have fy := Full.raise g (Full.act g f row live) l t
  constructor
  · exact twoForward g left right ex fy (P.extend (P.valid ok row live) l t)
  intro i hit
  obtain ⟨k,q,r⟩ := twoForward g right left (Full.rev g ex) (Full.rev g fy)
    (P.extend (P.valid ok' row live) l t) i hit
  exact ⟨k,q,Full.rev g r⟩

theorem orderedFull (a : Graph.Ordered g p u x y z) (b : Graph.Ordered g p u x' y' z')
    (e : Full p raw u x x') (f : Full p raw u y y') : Full p raw u z z' := by
  obtain ⟨_,_,m,n,r⟩ := a
  obtain ⟨_,_,m',n',r'⟩ := b
  exact doubleFull r r' (doubleFull m m' e e) (doubleFull n n' e f)

theorem orderedRaise (a : Graph.Ordered g p u x y z) (l : le u v) (sm : lt v s) :
    Graph.Ordered g p v x y z := by
  obtain ⟨m,n,p,q,r⟩ := a
  exact ⟨m,n,p.raise l sm,q.raise l sm,r.raise l sm⟩

theorem Doubled.read (a : Doubled (pair i j) w) (b : SlotAt w i x)
    (c : SlotAt w j y) : ∃ z, SlotAt w (couple i j) z ∧
    Graph.Double g p (w.point.col (num 0)) x y z := by
  obtain ⟨u,v,z,h,k,r,m⟩ := a _ _ rfl
  rw [← b.unique h,← c.unique k] at m
  exact ⟨z,r,m⟩

theorem readOrdered (a : Doubled (pair i i) w) (b : Doubled (pair i j) w)
    (c : Doubled (pair (couple i i) (couple i j)) w)
    (u : SlotAt w i x) (v : SlotAt w j y) :
    ∃ z, SlotAt w (ordered i j) z ∧ Graph.Ordered g p (w.point.col (num 0)) x y z := by
  obtain ⟨m,h,p⟩ := a.read u u
  obtain ⟨n,t,q⟩ := b.read u v
  obtain ⟨z,f,r⟩ := c.read h t
  exact ⟨z,f,m,n,p,q,r⟩

#print axioms orderedFull
#print axioms readOrdered
end LTF.DESCENT.Digit
