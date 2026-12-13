import LTF.B.TracePA

namespace LTF.B.Internal
open Laver.Arith
variable {m n w : Nat}

/-- Two-premise Horn clauses with term patterns and implicit universal closure.
Position 0 is the always available empty premise. -/
structure Clause where
  arity : Nat
  lhs : Term arity
  rhs : Term arity
  head : Term arity

namespace Horn

def action (C : Clause) (s x : Term n) (v : Vec C.arity n) :=
  Form.imp (.eq x (C.head.sub v))
    (.imp (bit s (C.lhs.sub v)) (.imp (bit s (C.rhs.sub v)) (bit s x)))

def clause (C : Clause) (s x : Term n) :=
  bind false n C.arity (action C (upN C.arity s) (upN C.arity x) (slots n C.arity))

def rules (s x : Term n) : List Clause → Form n
  | [] => .eq x x
  | c :: cs => .and (clause c s x) (rules s x cs)

def closed (cs : List Clause) (b s : Term n) :=
  Form.and (bit s (.num 0))
    (.all (.imp (Order.le (.var 0) b.lift) (rules s.lift (.var 0) cs)))

def force (cs : List Clause) (b a : Term n) :=
  Form.all (.imp (closed cs b.lift (.var 0)) (bit (.var 0) a.lift))

def prov (cs : List Clause) (a : Term n) :=
  Form.ex (force cs (.var 0) a.lift)

theorem sub_action (C : Clause) (σ : Sub n m) (s x : Term n) (v : Vec C.arity n) :
    (action C s x v).sub σ = action C (s.sub σ) (x.sub σ) (VSub σ v) := by
  simp only [action, Form.sub, Trace.sub_bit, seqTerm]
  rfl

theorem sub_clause (C : Clause) (σ : Sub n m) (s x : Term n) :
    (clause C s x).sub σ = clause C (s.sub σ) (x.sub σ) := by
  rw [clause,bind_sub,sub_action,upper_sub,upper_sub,slot_sub]; rfl

theorem sub_rules (cs : List Clause) (σ : Sub n m) (s x : Term n) :
    (rules s x cs).sub σ = rules (s.sub σ) (x.sub σ) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [rules, Form.and, Form.sub, sub_clause, ih]

theorem sub_closed (cs : List Clause) (σ : Sub n m) (b s : Term n) :
    (closed cs b s).sub σ = closed cs (b.sub σ) (s.sub σ) := by
  simp only [closed,Form.and,Form.sub,Trace.sub_bit,sub_rules,Order.sub_le,up_term]
  rfl

theorem sub_force (cs : List Clause) (σ : Sub n m) (b a : Term n) :
    (force cs b a).sub σ = force cs (b.sub σ) (a.sub σ) := by
  simp only [force, Form.sub, sub_closed, Trace.sub_bit, up_term]; rfl

theorem sub_prov (cs : List Clause) (σ : Sub n m) (a : Term n) :
    (prov cs a).sub σ = prov cs (a.sub σ) := by
  simp only [prov, Form.ex, Form.sub, sub_force, up_term]; rfl

end Horn
end LTF.B.Internal
