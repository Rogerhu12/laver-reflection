import LTF.TOP3.OrbitAppend
import LTF.TOP3.CommandLocal

/-! Turn a finite table into commands on full column worlds. The
default off-tape sign has an empty negative test. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l j c v d X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def emptySign {W : Type} (F : Frame M W) : Sign F where
  pos := Test.top F
  neg := ⟨fun _ => False,fun _ r => r,fun _ r => r⟩
  reject := by
    refine ⟨fun _ a => a,?_⟩
    intro Q n cl w v step g
    obtain ⟨_,k,_⟩ := F.cut step (le_of_lt (lt_succ_self _))
    exact cl k ⟨g,trivial⟩

noncomputable def tests (L : Series T h H l) (P : Slots T h M) (v : M) (hd : lt d H)
    (c : M) : Sign (Point.frame L P) := open Classical in
  if h : lt c d then
    let k := affordable hd h
    let A := hull L P (le_of_lt k) (Pos v c)
    ⟨A.test L (le_of_lt k),A.deny.test L (succ_le_of_lt k),A.reject L k⟩
  else emptySign _

theorem testPos (L : Series T h H l) (P : Slots T h M) (v : M) (hd : lt d H) (hc : lt c d) :
    (tests L P v hd c).pos =
      (hull L P (le_of_lt (affordable hd hc)) (Pos v c)).test L (le_of_lt (affordable hd hc)) := by
  rw [tests,dif_pos hc]

theorem testNeg (L : Series T h H l) (P : Slots T h M) (v : M) (hd : lt d H) (hc : lt c d) :
    (tests L P v hd c).neg =
      (hull L P (le_of_lt (affordable hd hc)) (Pos v c)).deny.test L
        (succ_le_of_lt (affordable hd hc)) := by
  rw [tests,dif_pos hc]

theorem Point.active (w : Point L P) {r : M} (hr : le r H)
    (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    Active L P r w.time j w.arg := by
  have f := w.front.cut hr
  have ok := w.valid
  rw [src] at f ok
  exact ⟨w.bound,row,f.top,ok⟩

namespace Good
variable (g : Good L e atom v d)
include g

theorem pos (hd : lt d H) (hc : lt c d) (w : Point L P)
    (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    (tests L P v hd c).pos w ↔ Pos v c (addr w.time j w.arg) := by
  rw [testPos _ _ _ _ hc]
  exact ((g.rep hd hc).test (le_of_lt (affordable hd hc)) w row src).symm

theorem negative (hd : lt d H) (hc : lt c d) (w : Point L P)
    (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    (tests L P v hd c).neg w ↔ Neg v c (addr w.time j w.arg) := by
  rw [testNeg _ _ _ _ hc]
  exact ((g.repNeg hd hc).test (succ_le_of_lt (affordable hd hc)) w row src).symm

theorem listed (hd : lt d H) :
    Listed L P (tests L P v hd) (fun c z => lt c d ∧ Neg v c z) := by
  intro c w j row src
  by_cases hc : lt c d
  · exact (g.negative hd hc w row src).trans ⟨fun k => ⟨hc,k⟩,And.right⟩
  rw [tests,dif_neg hc]
  exact ⟨False.elim,fun k => hc k.1⟩

end Good

theorem onTrial {a : Chain T h H l X} (g : Good a.series e atom v d)
    (hd : lt d H) (dom : Definable₂ P.ok) :
    Definable₂ (Valid (Test.top (Point.frame a.series P)) (tests a.series P v hd)) := by
  apply expressed (g.listed hd) _ dom
  unfold Definable₂
  apply dp_and
  · apply dp_lt <;> first | apply dt_var | apply dt_const
  · apply dpNeg <;> first | apply dt_var | apply dt_const

#print axioms onTrial
end LTF.TOP3.Command
