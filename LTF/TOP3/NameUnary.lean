import LTF.TOP3.NameChoose
import LTF.TOP3.NameNatural

/-! Both signs of the variable, zero and successor graphs. -/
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

theorem quantCharge {m : Nat} (h : m < 16) (x a : M) : le (num m) (quant x a) := by
  have low : lt (num m : M) (pow (num 2) (num 4)) := by
    rw [← num_pow]
    exact num_lt.mpr h
  change le (num m) (mul (pow (num 2) (num 4)) (S (mul (num 2) (pair x (pair a (num 0))))))
  exact le_trans (le_of_lt low) (le_mul_of_pos_right _ (zero_lt_succ _))

private def openSucc (i j r : Nat) : B.Fm :=
  .all r (B.ZFHelpers.iffF (.mem r j) (B.ZFHelpers.orF (.mem r i) (.eq r i)))

private theorem openSuccCode (i j r : Nat) :
    (num (openSucc i j r).code : M) = quant (num r) (succTest (num i) (num j) (num r)) := by
  simp only [openSucc,B.ZFHelpers.iffF,B.ZFHelpers.andF,B.ZFHelpers.orF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] <;> rfl

private theorem closedSuccCode :
    (num (B.succAt 0 1).code : M) = quant (num 7) (succTest (num 0) (num 1) (num 7)) := by
  have e : B.succAt 0 1 = openSucc 0 1 7 := rfl
  rw [e,openSuccCode]

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem emptyAnswer (hc : lt (quant k (opposite (holds k i))) d) (ne : i ≠ k)
    (a : Load w i x) :
    Out (signs L p v hd) (quant k (opposite (holds k i))) w (x = beta (num 0)) := by
  constructor
  · rintro rfl z step
    exact Test.after step (quantCharge (m := 1) (by decide) ..)
      (fun t => emptyYes g hd f hc ne a t)
  intro bad z step
  exact Test.after step (quantCharge (m := 2) (by decide) ..)
    (fun t => nonemptyNo g hd f hc ne a bad t)

theorem succAnswer (hc : lt (quant k (succTest i j k)) d) (ik : i ≠ k) (jk : j ≠ k)
    (a : Load w i (beta n)) (b : Load w j y) :
    Out (signs L p v hd) (quant k (succTest i j k)) w (y = beta (S n)) := by
  constructor
  · rintro rfl z step
    exact Test.after step (quantCharge (m := 6) (by decide) ..)
      (fun t => succYes g hd f hc ik jk a b t)
  intro bad z step
  exact Test.after step (quantCharge (m := 8) (by decide) ..)
    (fun t => differentSucc g hd f hc ik jk a b bad t)

omit f in
theorem variableGraph (entry : Gets a i k) (m y : M) :
    Graph L p v hd (add m (S i)) a (bin 0 (high m) y) y k := by
  have depth : add m (S i) = add i (S m) := by
    rw [add_succ,add_succ,add_comm m i]
  apply graph_iff.mpr
  refine ⟨fun u _ h => (h i m depth k entry).mono (le_add_right ..),?_⟩
  intro w x own load hc
  have source : Load w (high m) (beta k) := own.2 i m depth k entry
  exact (outEq g hd hc source load).change eq_comm

theorem zeroGraph (hz : Fresh δ j y) : Graph L p v hd δ a (emptyAt y) y (num 0) := by
  obtain ⟨i,rfl,_,_⟩ := hz
  apply graph_iff.mpr
  refine ⟨fun u h _ => (oldFits h).mono (le_add_right ..),?_⟩
  intro w x _ load hc
  apply copyResult g hd f (D := Test.top _) (n := num 0) hc
    (high_ne_low i 0 (by decide)) trivial ⟨x,load,Iff.rfl⟩
  intro w u x _ _ f₀ low
  have eq : (num (B.nm 0 0).code : M) =
      quant (num 7) (opposite (holds (num 7) (num 0))) := by
    simp only [B.nm,B.emptyAt,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    <;> rfl
  rw [eq] at low ⊢
  exact emptyAnswer g hd f low (fun t => (by decide : (0 : Nat) ≠ 7) (num_inj.mp t)) f₀

theorem successorGraph (growth : ∀ n, Grows L p d n) (bound : le δ j)
    (hz : Fresh δ j y) (child : Graph L p v hd δ a c (high j) k) :
    Graph L p v hd δ a (succAt j y c) y (S k) := by
  have ne := fresh_ne hz
  obtain ⟨i,rfl,_,_⟩ := hz
  let tail := loc 0 (high j) (loc 1 (high i) (num (B.succAt 0 1).code))
  have small : lt c (succAt j (high i) c) := by
    have l : lt (conj c tail) (succAt j (high i) c) :=
      lt_of_lt_of_le (lt_trans (lt_succ_self _) (lt_succ_self _)) (exShort ..)
    exact (conjLow l).1
  apply graph_iff.mpr
  refine ⟨child.1.succ.mono (succ_le_of_lt small),?_⟩
  intro w x src load hc
  let D := target L p d (high i) (S k) (x = beta (S k))
  apply chooseOne hd f growth (D := D) hc ⟨x,load,Iff.rfl⟩ src bound child
  intro w u own _ alt h low
  let E := (naturalTest L p d (high j) k).both D
  apply localize g hd f (D := E) low (high_ne_low j 0 (by decide))
    ⟨h,targetAlt own alt ne⟩
  · exact fun t => ⟨_,t.1⟩
  intro w u y t old hit new hc'
  have fixed : y = beta k := (proper w).unique old t.1
  rw [fixed] at new
  apply copyResult g hd f (D := naturalTest L p d (num 0) k) hc'
    (high_ne_low i 1 (by decide)) new (targetAlt t.2 hit (high_ne_low i 0 (by decide)))
  intro w u x a e b low'
  have a' : Load w (num 0) (beta k) := a
  have l := a'.alt e (fun t => Nat.zero_ne_one (num_inj.mp t))
  rw [closedSuccCode] at low' ⊢
  exact succAnswer g hd f low' (fun t => (by decide : (0 : Nat) ≠ 7) (num_inj.mp t))
    (fun t => (by decide : (1 : Nat) ≠ 7) (num_inj.mp t)) l b

#print axioms zeroGraph
#print axioms successorGraph
end LTF.TOP3.Command.Names
