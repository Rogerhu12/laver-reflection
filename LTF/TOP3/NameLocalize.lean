import LTF.TOP3.NameInput

/-! Copy a loaded value to a low variable of a finite arithmetic
template. The value being copied may move when the rejection
command changes columns. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)

open LTF.I.Translate.Internal (loc)
variable {D : Test (frame L p d)} {u : World L p d}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

omit f in
theorem outEq (hc : lt (equal i k) d) (a : Load w i x) (b : Load w k y) :
    Out (signs L p v hd) (equal i k) w (x = y) :=
  Out.now (eqYes g hd hc a b) (eqNo g hd hc a b)

omit f in
theorem outMem (hc : lt (holds i k) d) (a : Load w i x) (b : Load w k y) :
    Out (signs L p v hd) (holds i k) w (mem x y) :=
  Out.now (memYes g hd hc a b) (memNo g hd hc a b)

theorem localize {k : Nat} (hc : lt (loc k i a) d) (ne : i ≠ num k)
    (o : D w) (has : ∀ {w}, D w → ∃ x, Load w i x)
    (copy : ∀ {w u x}, D w → Load w i x → (edits T p d).under (num k) w u →
      Load u (num k) x → lt a d → Out (signs L p v hd) a u P) :
    Out (signs L p v hd) (loc k i a) w P := by
  change lt (existsC (num k) (conj (equal (num k) i) a)) d at hc
  have hb := (exLow hc).2
  have he := (conjLow hb).1
  have ha := (conjLow hb).2
  constructor
  · intro yes z step
    apply f.witnessAt hc step
    intro y e
    have own := D.stable e o
    obtain ⟨x,hx⟩ := has own
    obtain ⟨u,hit,b⟩ := install y (exLow hc).1 hx.ok
    have eq := outEq g hd he b (hx.alt hit ne)
    have rest := copy own hx hit b ha
    exact ⟨u,hit,fun {_} t => (f.outBoth hb eq (fun _ => rest)).1 ⟨rfl,yes⟩ t⟩
  intro no z step
  apply f.forbidAt hc step o
  intro y u r e own hit
  obtain ⟨x,hx⟩ := has own
  obtain ⟨t,b⟩ := get u (exLow hc).1
  have eq := outEq g hd he b (hx.alt hit ne)
  have rest : t = x → Out (signs L p v hd) a u P := by
    rintro rfl
    exact copy own hx hit b ha
  exact (f.outBoth hb eq rest).2 (fun h => no h.2) e

theorem copyResult {k : Nat} (hc : lt (loc k i a) d) (ne : i ≠ num k)
    (pre : D w) (o : target L p d i n P w)
    (copy : ∀ {w u x}, D w → (edits T p d).under (num k) w u → Load u (num k) x → lt a d →
      Out (signs L p v hd) a u (x = beta n)) :
    Out (signs L p v hd) (loc k i a) w P := by
  apply localize g hd f (D := D.both (target L p d i n P)) hc ne ⟨pre,o⟩
  · exact fun ⟨_,x,r,_⟩ => ⟨x,r⟩
  intro w u x own hx alt hit ha
  obtain ⟨y,r,t⟩ := own.2
  have e : x = y := (proper w).unique hx r
  subst y
  exact (copy own.1 alt hit ha).change t

#print axioms localize
#print axioms copyResult
end LTF.TOP3.Command.Names
