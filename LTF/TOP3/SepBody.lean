import LTF.TOP3.SepCascade

/-! Every proposed separating set either omits the next available
numeral or already contains zero. This gives an actual counter
assignment for its claimed universal property. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command LTF.TOP3.Command.Names
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord mem comparable ord_inj mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v x i j k a u r b n y m : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem distinguishes (low : lt (body x j k a r u n b) d) (hi : lt (num 2) h)
    (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (J : Load w j (beta (num 0))) (K : Load w k (omega M)) (A : Load w a (second M))
    (N : Load w n (omega M)) (B : Load w b m) (X : Load w x (beta y))
    (bad : (y ≠ num 0 ∧ ¬ mem (beta y) m) ∨ (y = num 0 ∧ mem (beta y) m))
    (path : (frame L p d).Step (num 20) w z) :
    (signs L p v hd (body x j k a r u n b)).neg z := by
  obtain ⟨c,start,last⟩ := Frame.parts (i := 17) (j := 3) path
  apply f.iffNo low last
  rcases bad with ⟨ne,miss⟩|⟨rfl,hit⟩
  · have absent := memNo g hd (iffLow low).1 X B miss
    exact .inr ⟨includes g hd f (iffLow low).2 hi kr ku ar au ru J K A N X ne start,
      (signs L p v hd _).neg.stable start absent⟩
  · have present := memYes g hd (iffLow low).1 X B hit
    have eq := eqYes g hd (insideNeg (conjLow (conjLow (iffLow low).2).2).1) X J rfl
    obtain ⟨u',go,tail⟩ := Frame.parts (i := 5) (j := 12) start
    have deny := rejectZero hd f (iffLow low).2 eq go
    exact .inl ⟨(signs L p v hd _).pos.stable start present,
      (signs L p v hd _).neg.stable tail deny⟩

omit g f in
theorem challenge (J : Load w j (beta (num 0))) (B : Load w b m)
    (path : (frame L p d).Step (num 1) w z) :
    ∃ y, Ok s (z.col (num 0)) (beta y) ∧
      ((y ≠ num 0 ∧ ¬ mem (beta y) m) ∨ (y = num 0 ∧ mem (beta y) m)) := by
  rcases oldOrLarge B.ok.2 with small|⟨i,k,rfl,l⟩
  · have e := later path
    refine ⟨width (w.col (num 0)),⟨z.front.bound (zero_le _),(newOrdinal _).mono e e⟩,
      .inl ⟨?_,fun hit => fresh _ (small _ hit)⟩⟩
    intro h
    exact fresh (w.col (num 0)) (by rw [h]; exact J.ok.2)
  · exact ⟨num 0,(J.stable path).ok,.inr ⟨rfl,comparable.mpr (.inl l)⟩⟩

theorem universalNo (low : lt (quant x (body x j k a r u n b)) d) (hi : lt (num 2) h)
    (kr : k ≠ r) (ku : k ≠ u) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (jx : j ≠ x) (kx : k ≠ x) (ax : a ≠ x) (nx : n ≠ x) (bx : b ≠ x)
    (J : Load w j (beta (num 0))) (K : Load w k (omega M)) (A : Load w a (second M))
    (N : Load w n (omega M)) (B : Load w b m)
    (path : (frame L p d).Step (num 22) w z) :
    (signs L p v hd (quant x (body x j k a r u n b))).neg z := by
  obtain ⟨c,start,tail⟩ := Frame.parts (i := 1) (j := 21) path
  obtain ⟨y,ok,bad⟩ := challenge J B start
  obtain ⟨c',hit,X⟩ := install c (varLow low) ok
  apply counter (n := 20) hd f low tail hit
  intro y step
  exact distinguishes g hd f (subLow low) hi kr ku ar au ru
    ((J.stable start).alt hit jx) ((K.stable start).alt hit kx)
    ((A.stable start).alt hit ax) ((N.stable start).alt hit nx)
    ((B.stable start).alt hit bx) X bad step

#print axioms universalNo
end LTF.TOP3.Sep
