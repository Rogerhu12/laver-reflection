import LTF.TOP3.NameEmpty
import LTF.TOP3.CommandOr

/-! Pairing on the actual trial. A new bag may require a fresh
level. The outer existential therefore spends one step before
installing its answer. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w y : World L p d} {i k j r x u z : M}

def paired (L : Series T h H l) (p : lt (num 0) h) (d i j k : M) : Test (frame L p d) where
  holds w := ∃ x u z, Load w i x ∧ Load w j u ∧ Load w k z ∧ Pairing x u z
  stable := by
    rintro _ _ _ e ⟨x,u,z,a,b,c,q⟩
    exact ⟨_,_,_,a.stable e,b.stable e,c.stable e,q⟩
  cov := by
    rintro w y ⟨m,row,col,arg⟩ ⟨x,u,z,a,b,c,q⟩
    have small := y.front.bound (zero_le _)
    rw [col] at small
    exact ⟨_,_,_,a.move row small arg,b.move row small arg,c.move row small arg,
      q.moves p a.ok b.ok c.ok row small⟩

def pairBody (i j k r : M) := iffC (holds r k) (disj (equal r i) (equal r j))
def pairCode (i j k r : M) := quant i (quant j (existsC k (quant r (pairBody i j k r))))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem pairPoint (hc : lt (pairBody i j k r) d)
    (a : Load w i x) (b : Load w j u) (c : Load w k z) (q : Pairing x u z)
    (e : (frame L p d).Step (num 5) w y) :
    (signs L p v hd (pairBody i j k r)).pos y := by
  have memB := (iffLow hc).1
  have left := (disjLow (iffLow hc).2).1
  have right := (disjLow (iffLow hc).2).2
  obtain ⟨t,h₀⟩ := get w (lhs (j := 1) k memB)
  apply f.iffOr hc e
  by_cases m : mem t z
  · refine .inl ⟨memYes g hd memB h₀ c m,?_⟩
    exact ((q t).mp m).imp (eqYes g hd left h₀ a) (eqYes g hd right h₀ b)
  · exact .inr ⟨memNo g hd memB h₀ c m,
      eqNo g hd left h₀ a (fun eq => m ((q _).mpr (.inl eq))),
      eqNo g hd right h₀ b (fun eq => m ((q _).mpr (.inr eq)))⟩

theorem allMembers (hc : lt (quant r (pairBody i j k r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (q : paired L p d i j k w) (e : (frame L p d).Step (num 6) w y) :
    (signs L p v hd (quant r (pairBody i j k r))).pos y := by
  apply f.allYes (k := 5) (D := paired L p d i j k) hc e q
  rintro a b z step ⟨_,_,_,xi,xj,xk,m⟩ hit
  exact pairPoint g hd f (subLow hc) (xi.alt hit ir) (xj.alt hit jr) (xk.alt hit kr) m step

theorem makePair (hc : lt (existsC k (quant r (pairBody i j k r))) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i x) (b : Load w j u) (e : (frame L p d).Step (num 9) w y) :
    (signs L p v hd (existsC k (quant r (pairBody i j k r)))).pos y := by
  obtain ⟨z,first,next⟩ := Frame.parts (i := 1) (j := 8) e
  obtain ⟨v,atNext,q⟩ := pairing a.ok.2 b.ok.2
  have l := later first
  have ok : Ok s (z.col (num 0)) v := ⟨z.front.bound (zero_le _),atNext.mono l l⟩
  obtain ⟨z',hit,loaded⟩ := install z (exLow hc).1 ok
  have pairedNow : paired L p d i j k z' :=
    ⟨_,_,_,(a.stable first).alt hit ik,(b.stable first).alt hit jk,loaded,q⟩
  exact f.exLater (k := 6) hc next hit fun {v'} step =>
    allMembers g hd f (exLow hc).2 ir jr kr pairedNow step

theorem doubleton (hc : lt (pairCode i j k r) d)
    (ik : i ≠ k) (jk : j ≠ k) (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 11) (pairCode i j k r) := by
  apply f.validAll (k := 10) hc
  apply f.validAll (k := 9) (subLow hc)
  apply validAt
  intro w y e
  obtain ⟨x,a⟩ := get w (varLow hc)
  obtain ⟨u,b⟩ := get w (varLow (subLow hc))
  exact makePair g hd f (subLow (subLow hc)) ik jk ir jr kr a b e

theorem pairs (hc : lt (num B.ZAx.pair.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 11) (num B.ZAx.pair.form.code) := by
  have eq : (num B.ZAx.pair.form.code : M) = pairCode (num 0) (num 1) (num 2) (num 3) :=
    H6.Literal.pairLabelCode
  rw [eq] at hc ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro u v' path bad
  exact doubleton g hd f hc (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) path bad

#print axioms pairs
end LTF.TOP3.Command.Names
