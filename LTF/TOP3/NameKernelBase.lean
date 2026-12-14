import LTF.TOP3.NameLabels

/-! Primitive tests needed for the three recursion clauses.
The one template has an outer negated universal implication. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem emptyAt (i : Nat) (a : Load w (num i) x) (hc : lt (num (B.nm 0 i).code) d) :
    Out (signs L p v hd) (num (B.nm 0 i).code) w (x = beta (num 0)) := by
  rw [emptyLabel] at hc ⊢
  apply emptyAnswer g hd f hc _ a
  apply neq
  unfold eSlot
  split <;> omega

theorem successorAt (i j : Nat) (a : Load w (num i) (beta k)) (b : Load w (num j) x)
    (hc : lt (num (B.succAt i j).code) d) :
    Out (signs L p v hd) (num (B.succAt i j).code) w (x = beta (S k)) := by
  rw [succLabel] at hc ⊢
  apply succAnswer g hd f hc _ _ a b
  all_goals
    apply neq
    unfold sSlot
    split <;> omega

omit g f in
private theorem negShort (a : M) : le a (opposite a) :=
  le_of_lt (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))

omit g f in
private theorem negDelay (a : M) : le (S a) (opposite a) :=
  succ_le_of_lt (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))

theorem oneAt (i : Nat) (a : Load w (num i) x) (hc : lt (num (B.nm 1 i).code) d) :
    Out (signs L p v hd) (num (B.nm 1 i).code) w (x = beta (num 1)) := by
  rw [oneLabel] at hc ⊢
  have al := insideNeg hc
  have ar := subLow al
  have nlo := argR ar
  have ne : (num i : M) ≠ num (1-i) := neq (by omega)
  constructor
  · intro yes z step
    have init : Ok s (w.col (num 0)) (beta (num 0)) :=
      ⟨w.front.bound (zero_le _),betaDepth (lt_of_lt_of_le p w.front.start)⟩
    obtain ⟨y,hit,load⟩ := install w (varLow al) init
    have emp := emptyAt g hd f _ load (argL ar)
    have succ := successorAt g hd f _ _ load (a.alt hit ne) (insideNeg nlo)
    rw [numeral 0] at yes
    rw [f.flip hc]
    apply Test.after step (negShort _)
    apply f.everyNo al hit
    apply f.impliesNo ar (fun {_} t => emp.1 rfl t)
    intro u e
    apply Test.after e (negDelay _)
    intro t e
    obtain ⟨z,l,r⟩ := Frame.last e
    exact f.double nlo r (succ.1 yes l)
  intro no z step
  apply Test.after step (negDelay _)
  intro q e
  obtain ⟨y,l,r⟩ := Frame.last e
  apply f.double hc r
  let D := target L p d (num i) (num 1) False
  have own : D w := ⟨x,a,iff_of_false no id⟩
  apply f.everyYes al own _ l
  intro w u own hit
  obtain ⟨t,a',bad⟩ := own
  obtain ⟨x,b⟩ := get u (varLow al)
  apply f.impliesYes ar (emptyAt g hd f _ b (argL ar))
  rintro rfl
  have succ := successorAt g hd f _ _ b (a'.alt hit ne) (insideNeg nlo)
  have wrong : t ≠ beta (S (num 0)) := by rw [← numeral 0]; exact bad.mp
  intro q e
  rw [f.flip nlo]
  exact Test.after e (negShort _) (fun {_} t => succ.2 wrong t)

#print axioms oneAt
end LTF.TOP3.Command.Names.Recursion
