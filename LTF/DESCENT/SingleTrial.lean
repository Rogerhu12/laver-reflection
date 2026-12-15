import LTF.DESCENT.OneSystem

/-! A single offset reading for the exact failed trial. Slot zero
is the largest required internal E index. Slot one is the actual
clipped line, or the current ZF line when there are no E instances. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.TOP3
open LTF.I.References (Checked)
open LTF.H6.Pieces.ZF (Case)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M : Type} [Ops M] [IsPA M]

def AtIndex (d t m s : M) :=
  ((∀ n, ¬ Uses d n) ∧ m = num 0 ∧ s = t) ∨
    (Peak d m ∧ ∃ c i p, Drops d i (extra m c p) ∧
      Checked (extra m c (num 0)) c ∧ s = extra m c (num 0))

theorem selectIndex (d t : M) : ∃ m s, AtIndex d t m s := by
  rcases lastIndex d with none | ⟨m,peak⟩
  · exact ⟨_,_,.inl ⟨none,rfl,rfl⟩⟩
  obtain ⟨c,i,p,r,h⟩ := peak.1
  exact ⟨m,_,.inr ⟨peak,c,i,p,r,h,rfl⟩⟩

omit [IsPA M] in
theorem AtIndex.bound {d t m s : M} (a : AtIndex d t m s) :
    (∀ n, Uses d n → le n m) ∧ ((∃ n, Uses d n) → Uses d m) := by
  rcases a with ⟨none,_,_⟩ | ⟨peak,_⟩
  · exact ⟨fun n h => (none n h).elim,fun ⟨n,h⟩ => (none n h).elim⟩
  exact ⟨peak.2,fun _ => peak.1⟩

def AtTrial (ρ : Fin 6 → M) (m s : M) :=
  ∃ (D : Offset.Display) (C : Offset.System D (ext m (ext s ρ))) (U : World M C.level.World),
    Prepared C U ∧ (Uses (ρ 3) m → TopTests C) ∧
    ∀ x a, Given (tail ρ) x a → U.holds (Repair.code a) (num 0) → sat (tail ρ) I.datum.hit

def OffsetSupply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q m s : N), Need ρ z q →
    AtIndex (ρ 3) (cell z q) m s → AtTrial ρ m s

theorem exclude (provide : OffsetSupply) (ρ : Fin 6 → M) {z q : M}
    (need : Need ρ z q) : False := by
  have localCtx : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => need.1 _ (.tail _ (.tail _ h))
  obtain ⟨x,a,given,ok⟩ := acceptedOutput ρ localCtx
  obtain ⟨m,s,k⟩ := selectIndex (ρ 3) (cell z q)
  obtain ⟨D,C,U,h,rank,read⟩ := provide M ρ z q m s need k
  exact miss ρ localCtx (read x a given (h.checked k.bound.1 k.bound.2 rank ok))

theorem offsetCase (provide : OffsetSupply) {b : B.Raw.A} (k : Kind b) : Case b := by
  apply (oneRow b).mpr
  intro N _ _ ρ z q ctx seen chk test
  apply Classical.byContradiction
  intro bad
  exact exclude provide ρ ⟨ctx,interior k ctx seen test,chk,⟨b,k,test⟩,bad⟩

theorem offsetLine (provide : OffsetSupply) : Pieces.Origin (I.Instruction.zf (.var 0)) :=
  Pieces.ZF.line (offsetCase provide .unions) (offsetCase provide .powers)
    (offsetCase provide .sep) (offsetCase provide .repl)

end LTF.DESCENT
