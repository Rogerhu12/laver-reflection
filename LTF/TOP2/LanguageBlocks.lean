import LTF.TOP2.BranchFullChain
import LTF.G.Ranks

/-!
# The closed sentence for three nested limits

The same assignment witnesses the two membership tests and all
three no-maximum clauses. The smaller ordinals are obtained by the
ordinary downward property of the largest ordinal.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Blocks
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord before comparable mem_ord)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r x y z a e f m q : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

open B.ZFHelpers (exF andF orF)

def closedF (i j k : Nat) : B.Fm :=
  .all j (.all k (.imp (.mem j i) (.imp (.mem k j) (.mem k i))))

def ordinalF (i j k r : Nat) : B.Fm :=
  andF (andF (closedF i j k) (.all j (.imp (.mem j i) (closedF j k r))))
    (.all j (.all k (.imp (.mem j i) (.imp (.mem k i)
      (orF (.eq j k) (orF (.mem j k) (.mem k j)))))))

def riseF (i j k : Nat) : B.Fm :=
  .all j (.imp (.mem j i) (exF k (andF (.mem k i) (.mem j k))))

def orderF (i j k r : Nat) : B.Fm :=
  exF r (andF (.mem r i) (andF (.mem i j) (.mem j k)))

def formulaAt (i j k a e r : Nat) : B.Fm :=
  exF i (exF j (exF k
    (andF (andF (ordinalF k a e r) (orderF i j k r))
      (andF (riseF i a e) (andF (riseF j a e) (riseF k a e))))))

def formula : B.Fm := formulaAt 0 1 2 3 4 5

theorem closed (i : Nat) : formula.free i = false := by
  by_cases h0 : i = 0
  · subst i
    decide
  by_cases h1 : i = 1
  · subst i
    decide
  by_cases h2 : i = 2
  · subst i
    decide
  by_cases h3 : i = 3
  · subst i
    decide
  by_cases h4 : i = 4
  · subst i
    decide
  by_cases h5 : i = 5
  · subst i
    decide
  simp [formula,formulaAt,ordinalF,closedF,orderF,riseF,exF,andF,orF,B.Fm.free,
    h0,h1,h2,h3,h4,h5]

private theorem ordinalCode (i j k r : Nat) :
    (num (ordinalF i j k r).code : M) = ordinalC (num i) (num j) (num k) (num r) := by
  simp only [ordinalF,closedF,andF,orF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem riseCode (i j k : Nat) :
    (num (riseF i j k).code : M) = riseC (num i) (num j) (num k) := by
  simp only [riseF,andF,exF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem orderCode (i j k r : Nat) :
    (num (orderF i j k r).code : M) = orderC (num i) (num j) (num k) (num r) := by
  simp only [orderF,andF,exF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem rawCode (i j k a e r : Nat) :
    (num (formulaAt i j k a e r).code : M) = code (num i) (num j) (num k) (num a) (num e) (num r) := by
  simp only [formulaAt,exF,andF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons,
    ordinalCode,riseCode,orderCode]
  <;> rfl

private theorem atCode (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (small : lt (num 3) h) (eq : q = code (num 0) (num 1) (num 2) (num 3) (num 4) (num 5))
    (lo : lt q d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 21) q := by
  rw [eq] at lo ⊢
  have ne {a b : Nat} (h : a ≠ b) : (num a : M) ≠ num b := fun e => h (num_inj.mp e)
  intro w z path no
  exact chainAt tbl logic lo
    ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),
     ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),
     ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩ small path no

theorem fullChain (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (small : lt (num 3) h) (lo : lt (num formula.code) d) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi)
      (num 21) (num formula.code) :=
  atCode tbl logic small (q := num formula.code) (rawCode 0 1 2 3 4 5) lo

theorem paid : Added.Paid [formula] 21 := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic height budget a ha lo
  have eq : a = formula := List.mem_singleton.mp ha
  subst a
  have small := lt_trans (num_lt.mpr (by decide : 3 < 21)) (lt_of_le_of_lt budget height)
  intro w z path no
  exact Closes.weaken (fullChain tbl logic small lo) budget path no

def Nested {α : Type} (r : α → α → Prop) :=
  ∃ a l t, G.Limit r a ∧ G.Limit r l ∧ G.Limit r t ∧ r a l ∧ r l t

theorem nested {α : Type} {r : α → α → Prop} (h : B.Valid r formula) (a : α) :
    Nested r := by
  have p := h (fun _ => a)
  simp only [formula,formulaAt,ordinalF,closedF,orderF,riseF,
    B.holds_exF,B.holds_andF,B.holds_orF,B.Fm.Holds] at p
  obtain ⟨x,y,z,⟨⟨⟨cl,her⟩,cmp⟩,b,bx,xy,yz⟩,left,mid,right⟩ := p
  have top : G.Ordinal r z :=
    ⟨fun a ha b hb => cl a b ha hb,fun a ha b hb c hc => her a ha b c hb hc,cmp⟩
  have upper : r y z := yz
  have lower : r x y := xy
  have first : r b x := bx
  have base := top.down upper
  exact ⟨x,y,z,⟨base.down lower,fun e => e b first,left⟩,
    ⟨base,fun e => e x lower,mid⟩,⟨top,fun e => e y upper,right⟩,lower,upper⟩

#print axioms fullChain
#print axioms paid
#print axioms nested
end LTF.TOP3.Command.Heredity.Expiry.Blocks
