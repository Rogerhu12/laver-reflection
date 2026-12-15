import LTF.TOP3.NameOrderBody
import LTF.TOP3.NameLocalize

/-! An invalid pair or graph entry remains invalid through every
change of row. The negative commands use this test at all images,
including witnesses not in the original image. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

def entryCode (i j k q a b r : M) :=
  existsC q (conj (holds q i) (orderedCode q j k a b r))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem orderedCore (fresh : Spare i j k a b r)
    (hc : lt (orderedCode i j k a b r) d)
    (c : Load w i x) (e : Load w j y) (t : Load w k z) :
    Out (signs L p v hd) (orderedCode i j k a b r) w (G.OP mem y z x) := by
  constructor
  · intro op z step
    exact orderedYes g hd f fresh hc c e t op step
  intro bad z step
  unfold orderedCode at hc step ⊢
  have h₂ := (exLow hc).2
  let D := forbidden L p d i j k (R := fun x y z => G.OP mem y z x)
    (by intro u x y z j a b c r m op; exact orderedReflect T p a b c r m op)
  have init : D w := ⟨_,_,_,c,e,t,bad⟩
  apply f.forbidAt hc step init
  rintro w₁ w₂ w₃ e₁ ⟨x,y,z,c₁,e₀,t₁,no⟩ j₁
  have mid : D w₂ :=
    ⟨_,_,_,c₁.alt j₁ fresh.ia,e₀.alt j₁ fresh.ja,t₁.alt j₁ fresh.ka,no⟩
  apply f.forbidAt h₂ e₁ mid
  rintro w₄ w₅ w₆ e₂ ⟨x,y,z,c₂,e',t₂,no'⟩ j₂
  obtain ⟨A,ha⟩ := get w₅ (exLow hc).1
  obtain ⟨B,hb⟩ := get w₅ (exLow h₂).1
  have ans := opBodyAnswer g hd f fresh (exLow h₂).2 (c₂.alt j₂ fresh.ib)
    (e'.alt j₂ fresh.jb) (t₂.alt j₂ fresh.kb) ha hb
  exact ans.2 (fun yes => no' ⟨A,B,yes⟩) e₂

theorem entryCore (iq : i ≠ q) (jq : j ≠ q) (kq : k ≠ q) (fresh : Spare q j k a b r)
    (hc : lt (entryCode i j k q a b r) d)
    (c : Load w i x) (e : Load w j y) (t : Load w k z) :
    Out (signs L p v hd) (entryCode i j k q a b r) w (G.Reads mem x y z) := by
  unfold entryCode at hc ⊢
  have rest := (exLow hc).2
  obtain ⟨edge,obj⟩ := conjLow rest
  constructor
  · intro yes v step
    apply f.witnessAt hc step
    intro u l
    have ok := graphBounded (c.stable l).ok.2 yes
    obtain ⟨A,me,op⟩ := yes
    obtain ⟨w',hit,ha⟩ := install (y := A) u (exLow hc).1
      ⟨u.front.bound (zero_le _),ok _ me⟩
    have lit := outMem g hd edge ha ((c.stable l).alt hit iq)
    have pair := orderedCore g hd f fresh obj ha ((e.stable l).alt hit jq)
      ((t.stable l).alt hit kq)
    refine ⟨_,hit,?_⟩
    intro z step
    exact (f.outBoth rest lit (fun _ => pair)).1 ⟨me,op⟩ step
  intro bad v step
  let D := forbidden L p d i j k (R := G.Reads mem)
    (by intro u x y z j a b c r m rd; exact entryReflect T p a b c r m rd)
  have init : D w := ⟨_,_,_,c,e,t,bad⟩
  apply f.forbidAt hc step init
  rintro w₁ w₂ w₃ e₁ ⟨x,y,z,c₁,e₀,t₁,no⟩ j₁
  obtain ⟨A,ha⟩ := get w₂ (exLow hc).1
  have lit := outMem g hd edge ha (c₁.alt j₁ iq)
  have pair := orderedCore g hd f fresh obj ha (e₀.alt j₁ jq) (t₁.alt j₁ kq)
  exact (f.outBoth rest lit (fun _ => pair)).2 (fun yes => no ⟨A,yes⟩) e₁

#print axioms orderedCore
#print axioms entryCore
end LTF.TOP3.Command.Names
