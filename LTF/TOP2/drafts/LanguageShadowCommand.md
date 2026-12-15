import LTF.TOP2.LanguageShadowPair
import LTF.TOP2.LanguageShadowBound
import LTF.TOP2.LanguageBlocks

/-!
# A positive command with two distinct, coextensive low witnesses

All assignments and movements use the same graded domain. The old
two is used for the height and transitivity tests.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shadow
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def code (k r i j n : M) :=
  existsC k (existsC r (conj (apart k r i) (boundC r i j n)))

theorem openAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (S (S (num 0))) h) (tall : le (num 5) H)
    (lo : lt (code k r i j n) d) (kr : k ≠ r) (ki : k ≠ i)
    (ri : r ≠ i) (rj : r ≠ j) (rn : r ≠ n) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 15) (code k r i j n) := by
  apply validAt
  intro w o path
  obtain ⟨m,first,last⟩ := Frame.parts (i := 1) (j := 14) path
  have edge := Point.forward first zero_lt_one
  have small := lt_of_le_of_lt (succ_le_of_lt edge.sep) (m.front.bound (zero_le _))
  obtain ⟨a,rep⟩ := prepare w tall small
  obtain ⟨u,edit,q,tr⟩ := enter w rep.1 first k (exLow lo).1
  have pin : Shelter.Pin w a k u q := ⟨tr.row,tr.edge,tr.fits,tr.value⟩
  have sub := (exLow lo).2
  obtain ⟨z,change,two⟩ := installOld (x := beta (S (S (num 0)))) u (exLow sub).1
    ⟨u.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le pos u.front.start)⟩
  apply logic.exLater (k := 12) lo last edit
  intro b' step
  apply logic.exLater (k := 10) sub step change
  intro y time
  obtain ⟨t,start,finish⟩ := Frame.parts (i := 8) (j := 2) time
  obtain ⟨s',test,done⟩ := Frame.parts (i := 7) (j := 1) start
  have h := (exLow sub).2
  apply logic.andYes h finish
  · apply (verdict c g p v hi (apart k r i)).pos.stable done
    exact apartAt tbl logic pos tall rep (pin.edit kr change) two (conjLow h).1 ki ri test
  exact boundAt tbl logic pos (conjLow h).2 ri rj rn two start

open B.ZFHelpers (exF andF iffF)

def apartF (k r i : Nat) : B.Fm :=
  andF (.neg (.eq k r)) (.all i (iffF (.mem i k) (.mem i r)))

def boundF (r i j n : Nat) : B.Fm :=
  andF (.all i (.all j (.all n (.imp (.mem i r) (.imp (.mem j i) (.neg (.mem n j)))))))
    (Blocks.closedF r i j)

def formulaAt (k r i j n : Nat) : B.Fm :=
  exF k (exF r (andF (apartF k r i) (boundF r i j n)))

def formula : B.Fm := formulaAt 5 1 2 3 4

theorem closed (i : Nat) : formula.free i = false := by
  simp [formula,formulaAt,apartF,boundF,Blocks.closedF,exF,andF,iffF,B.Fm.free]
  <;> grind

private theorem apartCode (k r i : Nat) :
    (num (apartF k r i).code : M) = apart (num k) (num r) (num i) := by
  simp only [apartF,andF,iffF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem boundCode (r i j n : Nat) :
    (num (boundF r i j n).code : M) = boundC (num r) (num i) (num j) (num n) := by
  simp only [boundF,Blocks.closedF,andF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem rawCode (k r i j n : Nat) :
    (num (formulaAt k r i j n).code : M) = code (num k) (num r) (num i) (num j) (num n) := by
  simp only [formulaAt,exF,andF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons,
    apartCode,boundCode]
  <;> rfl

private theorem atCode {q : M} (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 2) h) (eq : q = code (num 5) (num 1) (num 2) (num 3) (num 4))
    (lo : lt q d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 15) q := by
  rw [eq] at lo ⊢
  rw [numeral 1,numeral 0] at pos
  have tall := le_of_lt (lt_trans (exLow lo).1 hi)
  have ne {a b : Nat} (q : a ≠ b) : (num a : M) ≠ num b := fun e => q (num_inj.mp e)
  exact openAt tbl logic pos tall lo (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))

theorem fullShadow (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (pos : lt (num 2) h) (lo : lt (num formula.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 15) (num formula.code) :=
  atCode tbl logic pos (q := num formula.code) (rawCode 5 1 2 3 4) lo

theorem paid : Added.Paid [formula] 15 := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic height budget q hq lo
  have eq : q = formula := List.mem_singleton.mp hq
  subst q
  have pos := lt_trans (num_lt.mpr (by decide : 2 < 15)) (lt_of_le_of_lt budget height)
  intro w z path no
  exact Closes.weaken (fullShadow tbl logic pos lo) budget path no

theorem read {α : Type} {r : α → α → Prop} (h : B.Valid r formula) (x : α) :
    ∃ a b, a ≠ b ∧ (∀ y, r y a ↔ r y b) ∧
      (∀ y z q, r y b → r z y → ¬ r q z) ∧ G.Closed r b := by
  have m := h (fun _ => x)
  simp only [formula,formulaAt,apartF,boundF,Blocks.closedF,B.holds_exF,
    B.holds_andF,B.holds_iffF,B.Fm.Holds] at m
  obtain ⟨a,b,⟨ne,all⟩,short,cl⟩ := m
  exact ⟨a,b,ne,all,short,fun y hy z hz => cl y z hy hz⟩

#print axioms fullShadow
#print axioms paid
#print axioms read
end LTF.TOP3.Command.Heredity.Expiry.Shadow
