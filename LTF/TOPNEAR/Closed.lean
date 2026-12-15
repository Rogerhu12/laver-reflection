import LTF.TOPNEAR.Membership

/-! A raw child of an old representative need only be visible
at the current column. Inheritance fixes it under the crossing,
so that it is a member of the moved cut. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

theorem belowImage (cr : Pinned.Cross w o m r j) (old : Earlier w m z)
    (slot : SlotAt w z a) (xo : SlotAt w i x)
    (xy : presentIn p raw (w.point.col (num 0)) x y)
    (yz : presentIn p raw (w.point.col (num 0)) y a) :
    presentIn p raw (o.point.col (num 0)) (P.push j x) (P.push j a) := by
  obtain ⟨b,atB,same⟩ := (read old slot).mp yz
  obtain ⟨t,h,e⟩ := presentCongr g w.point.front.base
    (fullSelf g p (oldOk g xo.ok)) same xy
  have ok := (slots g p).extend atB
    (le_of_lt ((w.earlier (before old)).before (zero_le _) (zero_le _)))
    (w.point.front.bound (zero_le _))
  have fix := g.context.prior (oldOk g atB) (oldOk g ok) h cr.fixes
  have eq := Full.act g e cr.row (inMotion cr).lim
  rw [← (inMotion cr).head,fix] at eq
  have atA := (inMotion cr).carry slot
  exact presentCongr g o.point.front.base (Full.rev g eq)
    (fullSelf g p (oldOk g atA.ok)) (crosses cr old atA (child g p ok h))

theorem closedAt (sc : Scored c g p v hi k n u w.point o.point last.point)
    (step : Pinned.Step (num 3) o y₀) (one : lt (num 1) d)
    (cuts : HasCuts o k) (key : Key z) : ClosedAt k (bit u) z := by
  intro x y b t f xy yz
  obtain ⟨m,old⟩ := cuts z key (lt_trans addressRight t)
  obtain ⟨a,az,_⟩ := old.stored
  obtain ⟨x',ax⟩ := readSlot o (cheap (lt_trans addressLeft b) sc.room)
  obtain ⟨y',ay⟩ := readSlot o (cheap (lt_trans addressRight b) sc.room)
  rw [numeral 2] at step
  obtain ⟨j,w',_,cr,_⟩ := step.cross (before old) (lt_of_le_of_lt (zero_le d) hi)
  have t' := belowImage cr old az ax ((memRead sc b ax ay).mp xy) ((memRead sc t ay az).mp yz)
  apply Classical.byContradiction
  intro no
  have bad : lose v hi o token (entry x z) := (sc.neg f).mp no
  have bad' : lose v hi w' token (entry x z) :=
    (verdict c g p v hi token).neg.cov (atMove _ cr.move.forget) bad
  exact reject sc.good hi (lowCode f sc.room) one
    ((inMotion cr).carry ax) ((inMotion cr).carry az) bad' t'

#print axioms belowImage
#print axioms closedAt
end LTF.TOPJOIN.Near
