import LTF.TOP3.NameRelation

/-! Naturalness and the translated guard. The limiting ordinal
is available already at the first stage of the checked sequence. -/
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
open LTF.I.Translate.Internal (loc natural emptyAt succAt opAt twoAt bin)
open LTF.SUPPLY.TranslatePositive (high_ne_low fresh_ne fresh_more)

open LTF.I.Translate.Internal (guardAt)

noncomputable def finiteTest (L : Series T h H l) (p : lt (num 0) h) (d i : M)
    (P : Prop) : Test (frame L p d) where
  holds w := ∃ x, Load w i x ∧ ((∃ k, x = beta k) ↔ P)
  stable := by
    rintro n w z e ⟨x,a,b⟩
    exact ⟨x,a.stable e,b⟩
  cov := by
    rintro w z e ⟨x,a,b⟩
    change Point.Move w z at e
    obtain ⟨j,row,col,arg⟩ := e
    have k' : lt (T.action j (w.col (num 0))) s := by
      change lt (image T j w.col (num 0)) s
      rw [← col]
      exact z.front.bound (zero_le _)
    have eq : (∃ k, push s t j x = beta k) ↔ ∃ k, x = beta k :=
      exists_congr (fun _ => fixedEq a row k')
    exact ⟨_,Load.move a row k' arg,eq.trans b⟩

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (p₁ : lt (num 1) h)
include p₁

theorem naturalAnswer (hc : lt (natural (high i)) d) (a : Load w (high i) x) :
    Out (signs L p v hd) (natural (high i)) w (∃ k, x = beta k) := by
  let D := finiteTest L p d (high i) (∃ k, x = beta k)
  apply localize g hd f (D := D) hc (high_ne_low i 0 (by decide)) ⟨x,a,Iff.rfl⟩
  · exact fun ⟨x,r,_⟩ => ⟨x,r⟩
  intro w u x o h _ b low
  obtain ⟨y,r,t⟩ := o
  have e : x = y := (proper w).unique h r
  subst y
  apply Out.change _ t
  exact ⟨fun yes {_} step => (naturalG g hd f p₁ low b step).1 yes,
    fun no {_} step => (naturalG g hd f p₁ low b step).2 no⟩

theorem guardAnswer (hc : lt (guardAt δ) d)
    (a : Load w (high δ) x) (b : Load w (high (S δ)) (beta k)) :
    Out (signs L p v hd) (guardAt δ) w (∃ i, lt i k ∧ x = beta i) := by
  have h := naturalAnswer g hd f p₁ (conjLow hc).1 a
  have t := outMem g hd (conjLow hc).2 a b
  apply (f.outBoth hc h (fun _ => t)).change
  exact ⟨fun r => (H6.History.below ..).mp r.2,fun ⟨i,l,e⟩ =>
    ⟨⟨i,e⟩,(H6.History.below ..).mpr ⟨i,l,e⟩⟩⟩

#print axioms guardAnswer
end LTF.TOP3.Command.Names
