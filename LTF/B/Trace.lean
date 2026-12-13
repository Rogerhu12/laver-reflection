import LTF.B.Vector
import LTF.B.Order
import LTF.B.Terms

namespace LTF.B.Internal
open Laver.Arith
variable {n m w : Nat}

def bit (s i : Term n) : Form n :=
  .ex (.ex (.and (.lt (.var 0) (.pow (.num 2) i.lift.lift))
    (.eq s.lift.lift (.add (pairT i.lift.lift (.var 1)) (.var 0)))))

structure Machine (w : Nat) where
  initial : Env w
  step : Laver.Arith.Sub w w

def Machine.run (M : Machine w) : Nat → Env w
  | 0 => M.initial
  | k+1 => M.step.pull (M.run k)

namespace Trace

def first (M : Machine w) : Vec w n := fun j => .num (M.initial j)
def step (M : Machine w) (v : Vec w n) : Vec w n := fun j => (M.step j).sub v

def mark (s i : Term n) (v : Vec w n) := bit s (pairT i (listT (List.ofFn v)))

def fire (M : Machine w) (s i : Term n) (v : Vec w n) :=
  Form.imp (mark s i v) (mark s (next i) (step M v))

def rule (M : Machine w) (s i : Term n) :=
  bind false n w (fire M (upN w s) (upN w i) (slots n w))

def closed (M : Machine w) (s k : Term n) :=
  Form.and (mark s (.num 0) (first M))
    (.all (.imp (Order.le (.var 0) k.lift) (rule M s.lift (.var 0))))

def reach (M : Machine w) (i : Term n) (v : Vec w n) :=
  Form.all (.imp (closed M (.var 0) i.lift) (mark (.var 0) i.lift (bump v)))

theorem sub_bit (σ : Sub n m) (s i : Term n) :
    (bit s i).sub σ = bit (s.sub σ) (i.sub σ) := by
  simp only [bit,Form.ex,Form.and,Form.sub,Term.sub,sub_pairT,up_term]
  rfl

theorem sub_mark (σ : Sub n m) (s i : Term n) (v : Vec w n) :
    (mark s i v).sub σ = mark (s.sub σ) (i.sub σ) (VSub σ v) := by
  rw [mark,sub_bit,sub_pairT,sub_listT,List.map_ofFn]
  rfl

theorem sub_step (M : Machine w) (σ : Sub n m) (v : Vec w n) :
    VSub σ (step M v) = step M (VSub σ v) := by
  funext j
  exact seqTerm _ _ _

theorem sub_fire (M : Machine w) (σ : Sub n m) (s i : Term n) (v : Vec w n) :
    (fire M s i v).sub σ = fire M (s.sub σ) (i.sub σ) (VSub σ v) := by
  rw [fire,Form.sub,sub_mark,sub_mark,sub_step]; rfl

theorem sub_rule (M : Machine w) (σ : Sub n m) (s i : Term n) :
    (rule M s i).sub σ = rule M (s.sub σ) (i.sub σ) := by
  rw [rule,bind_sub,sub_fire,upper_sub,upper_sub,slot_sub]; rfl

theorem sub_closed (M : Machine w) (σ : Sub n m) (s k : Term n) :
    (closed M s k).sub σ = closed M (s.sub σ) (k.sub σ) := by
  simp only [closed,Form.and,Form.sub,sub_mark,sub_rule,Order.sub_le,up_term]; rfl

theorem sub_reach (M : Machine w) (σ : Sub n m) (i : Term n) (v : Vec w n) :
    (reach M i v).sub σ = reach M (i.sub σ) (VSub σ v) := by
  have e : VSub σ.up (bump v) = bump (VSub σ v) := funext fun j => up_term (v j) σ
  rw [reach,Form.sub,Form.sub,sub_closed,sub_mark,e,up_term]; rfl

def graph (M : Machine w) : Rel w := ⟨reach M, sub_reach M⟩

end Trace
end LTF.B.Internal
