import LTF.GROWTH.Witness.Data
import LTF.TOPQUOT.JointPair
import LTF.TOPQUOT.Front

/-! Transfer the two observations at exactly the same finite
cutoff, with their original numerical assignments. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}

theorem transferValid {W : M → Prop} (h : valid r b (DESCENT.Trial.R W) u)
    (rv : ∀ i, lt i (budget b) → (V i ↔ W i)) :
    valid r b (DESCENT.Trial.R V) u := by
  obtain ⟨x,t,l,no,src,⟨bound,up⟩,min⟩ := h
  refine ⟨x,t,l,no,src,⟨?_,?_⟩,?_⟩
  · intro i hi hl
    exact (rv _ (memLow hi hl)).trans (bound i hi hl)
  · intro i n hi hx hy v z
    exact (rv _ (memLow hx hy)).mpr (up i n hi hx hy v z)
  intro j i n hj hi ha hb val z m
  obtain ⟨q,a⟩ := min j i n hj hi ha hb val z ((rv _ (memLow hi hj)).mp m)
  exact ⟨(rv _ (memLow ha hj)).mpr q,a⟩

structure Book (D : Table M) (G : M → M → Prop) (r : Obstruction M) : Prop where
  graphs : Plots D
  defined : Definable₂ G
  move : ∀ i j, D.R i j ↔ D.R (shift i) (shift j)
  read : ∀ b, ∃ u, Sample b D.E D.R G u ∧ valid r b D.R u

theorem book (d : Definable V) (t : DESCENT.Trial.Truth V) (a : DESCENT.Trial.Atomic V)
    (df : Definable F) (cm : TOPJOIN.Common n V) (tr : TOPQUOT.Together V F (Observed r)) :
    Book (ofTrial d t a) (fun c e => F (pair c e)) r := by
  have obs : TOP2.Branch.Traced V (fun k U => DESCENT.Digit.Forward k U ∧ DESCENT.Digit.Back k U) := by
    intro l
    obtain ⟨m,U,W,h,o,g,_⟩ := tr l
    exact ⟨m,U,h,⟨o.1,o.2.1⟩,g⟩
  refine ⟨DESCENT.Digit.plots d t a (obs.map (fun _ _ e => e.1)) (obs.map (fun _ _ e => e.2)),
    app₁ df (dt_pair (dt_var 0) (dt_var 1)),?_,?_⟩
  · intro i j
    have e := (TOPQUOT.namedShift d t a cm).elementary
    exact TOPQUOT.movesMem e ((ofTrial d t a).cls i) ((ofTrial d t a).cls j)
  intro b
  obtain ⟨k,U,W,l,h,rv,rf⟩ := tr (budget b)
  obtain ⟨u,m⟩ := h.2.2
  obtain ⟨data,more⟩ := m b l
  exact ⟨u,data.transfer rv rf,transferValid more rv⟩

namespace Book

variable (B : Book D G r)
include B

theorem late : TOP2.Branch.Late (fun k u => Sample k D.E D.R G u) := by
  intro n
  obtain ⟨u,h,_⟩ := B.read (S n)
  exact ⟨S n,u,lt_succ_self _,h⟩

def arith := Assemble.arithmetic B.late B.graphs

def laws : Laws B.arith := Assemble.laws G B.defined B.late B.graphs

theorem two (a b : M) :
    ∃ k u, lt a k ∧ lt b k ∧ Sample k D.E D.R G u ∧ valid r k D.R u := by
  obtain ⟨u,h⟩ := B.read (pair a b)
  exact ⟨_,u,fst_lt_pair ..,snd_lt_pair ..,h⟩

theorem four (a b c d : M) :
    ∃ k u, lt a k ∧ lt b k ∧ lt c k ∧ lt d k ∧ Sample k D.E D.R G u ∧ valid r k D.R u := by
  obtain ⟨k,u,f,g,s⟩ := B.two (pair a b) (pair c d)
  exact ⟨k,u,lt_trans (fst_lt_pair ..) f,lt_trans (snd_lt_pair ..) f,
    lt_trans (fst_lt_pair ..) g,lt_trans (snd_lt_pair ..) g,s⟩

theorem input : D.R source block := by
  obtain ⟨k,u,h,_,s,_,_,_,_,v,_⟩ := B.two source source
  exact (s.block _ h).mpr ⟨_,v h⟩

theorem range (p : D.R i limit) : D.R i block := by
  obtain ⟨k,u,a,b,s,_,_,_,_,_,⟨t,_⟩,_⟩ := B.two i limit
  obtain ⟨m,v,_⟩ := (t i a b).mp p
  exact (s.block _ a).mpr ⟨m,v⟩

theorem base : D.R origin limit := by
  obtain ⟨k,u,a,b,s,_,_,l,_,_,⟨t,_⟩,_⟩ := B.two origin limit
  exact (t _ a b).mpr ⟨_,s.zero a,lt_of_le_of_lt (zero_le _) l⟩

theorem step (p : D.R i limit) : D.R (nextSlot i) limit := by
  obtain ⟨k,u,a,b,c,d,s,_,_,_,_,_,⟨t,h⟩,_⟩ :=
    B.four i limit (shift (nextSlot i)) (shift limit)
  obtain ⟨n,v,z⟩ := (t _ a b).mp p
  have l := lt_trans (TOPJOIN.shiftLt _) c
  exact (B.move _ _).mpr (h _ _ l c d (s.succ i a l n v) (succ_le_of_lt z))

end Book
#print axioms Book.step
end LTF.GROWTH.Witness
