import LTF.DESCENT.ReadAssemble

namespace LTF.DESCENT.Readout
open LTF.A.Model
open LTF.TOPQUOT (Table Kit)
open LTF.RULES.LongTrial.Number
open LTF.TOP2.Branch (Late)
variable {M : Type} [Ops M] [IsPA M] {D : Table M} {F : M → M → Prop}

namespace Assemble

def arithmetic (late : Late (fun k u => Sample k D.E D.R F u)) (graphs : Plots D) :
    D.Arithmetic where
  block := block
  zero := origin
  succ := nextSlot
  add i j := witness (op (num 0) i j)
  mul i j := witness (op (num 1) i j)
  pow i j := witness (op (num 2) i j)
  start := start late
  empty := empty late
  next := step late
  row := row late
  down := down late
  compare := Assemble.compare late
  plus := operation late graphs (num 0) (zero_le _) add (fun _ _ => .inl ⟨rfl,rfl⟩)
  times := operation late graphs (num 1) (by rw [numeral 1]; exact le_of_lt (lt_succ_self _))
    mul (fun _ _ => .inr (.inl ⟨rfl,rfl⟩))
  power := operation late graphs (num 2) (le_refl _) pow (fun _ _ => .inr (.inr ⟨rfl,rfl⟩))
  addZero := by
    intro i hi
    obtain ⟨k,u,h,s⟩ := late (witness (op (num 0) i origin))
    obtain ⟨v,hv⟩ := s.label (leftIndex h) hi
    exact (s.eq _ _ h (leftIndex h) _ _
      (s.plus hv (s.zero (rightIndex h)) h) hv).mpr (add_zero v)
  mulZero := by
    intro i hi
    obtain ⟨k,u,h,s⟩ := late (witness (op (num 1) i origin))
    obtain ⟨v,hv⟩ := s.label (leftIndex h) hi
    have z := s.zero (rightIndex h)
    exact (s.eq _ _ h (rightIndex h) _ _ (s.times hv z h) z).mpr (mul_zero v)
  powZero := by
    intro i hi
    obtain ⟨k,u,h,g,s⟩ := two late (witness (op (num 2) i origin)) (nextSlot origin)
    obtain ⟨v,hv⟩ := s.label (leftIndex h) hi
    have z := s.zero (rightIndex h)
    have one := s.succ origin (prev g) g _ z
    exact (s.eq _ _ h g _ _ (s.power hv z h) one).mpr ((pow_zero v).trans (numeral 0))
  addSucc := by
    intro i j hi hj
    obtain ⟨k,u,l,r,s⟩ := two late (witness (op (num 0) i (nextSlot j)))
      (nextSlot (witness (op (num 0) i j)))
    obtain ⟨v,hv⟩ := s.label (leftIndex l) hi
    have jLow := prev (rightIndex l)
    obtain ⟨w,hw⟩ := s.label jLow hj
    have a := s.plus hv (s.succ j jLow (rightIndex l) w hw) l
    have b := s.succ _ (prev r) r _ (s.plus hv hw (prev r))
    exact (s.eq _ _ l r _ _ a b).mpr (add_succ v w)
  mulSucc := by
    intro i j hi hj
    obtain ⟨k,u,l,r,s⟩ := two late (witness (op (num 1) i (nextSlot j)))
      (witness (op (num 0) (witness (op (num 1) i j)) i))
    obtain ⟨v,hv⟩ := s.label (leftIndex l) hi
    have jLow := prev (rightIndex l)
    obtain ⟨w,hw⟩ := s.label jLow hj
    have a := s.times hv (s.succ j jLow (rightIndex l) w hw) l
    have b := s.plus (s.times hv hw (leftIndex r)) hv r
    exact (s.eq _ _ l r _ _ a b).mpr (mul_succ v w)
  powSucc := by
    intro i j hi hj
    obtain ⟨k,u,l,r,s⟩ := two late (witness (op (num 2) i (nextSlot j)))
      (witness (op (num 1) (witness (op (num 2) i j)) i))
    obtain ⟨v,hv⟩ := s.label (leftIndex l) hi
    have jLow := prev (rightIndex l)
    obtain ⟨w,hw⟩ := s.label jLow hj
    have a := s.power hv (s.succ j jLow (rightIndex l) w hw) l
    have b := s.times (s.power hv hw (leftIndex r)) hv r
    exact (s.eq _ _ l r _ _ a b).mpr (pow_succ v w)

#print axioms arithmetic
end Assemble
end LTF.DESCENT.Readout
