import LTF.TOP3.NameEmpty
import LTF.H6.FreeExt

/-! An additional time step provides a distinguishing member even
when two names agreed on the entire old domain. Three command steps
then suffice to reject the membership biconditional at this member. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w y : World L p d} {i k j x z : M}

def sameness (i j k : M) := quant k (iffC (holds k i) (holds k j))
def extCode (i j k : M) := quant i (quant j (arrow (sameness i j k) (equal i j)))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem compareRows (hc : lt (sameness i j k) d) (ik : i ≠ k) (jk : j ≠ k)
    (a : Load w i x) (b : Load w j z)
    (yes : (signs L p v hd (sameness i j k)).pos w)
    (e : (frame L p d).Step (num 4) w y) : x = z := by
  obtain ⟨u,first,next⟩ := Frame.parts (i := 1) (j := 3) e
  apply ext a.ok.2 b.ok.2
  intro r whereAt
  have m := later first
  have ok : Ok s (u.col (num 0)) r := ⟨u.front.bound (zero_le _),whereAt.mono m m⟩
  obtain ⟨z',hit,installed⟩ := install u (varLow hc) ok
  have aw := (a.stable first).alt hit ik
  have bw := (b.stable first).alt hit jk
  obtain ⟨t,step,rel⟩ := lift next hit
  have h := subLow hc
  have w₁ := (iffLow h).1
  have w₂ := (iffLow h).2
  have base := (signs L p v hd _).pos.stable next ((signs L p v hd _).pos.stable first yes)
  constructor
  · intro r₁
    apply Classical.byContradiction
    intro r₂
    exact f.allClash hc rel base (f.iffNo h step
      (.inl ⟨memYes g hd w₁ installed aw r₁,memNo g hd w₂ installed bw r₂⟩))
  · intro r₂
    apply Classical.byContradiction
    intro r₁
    exact f.allClash hc rel base (f.iffNo h step
      (.inr ⟨memYes g hd w₂ installed bw r₂,memNo g hd w₁ installed aw r₁⟩))

theorem extensional (hc : lt (extCode i j k) d) (ik : i ≠ k) (jk : j ≠ k) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 7) (extCode i j k) := by
  have a := subLow hc
  have b := subLow a
  apply f.validAll (k := 6) hc
  apply f.validAll (k := 5) a
  rw [LTF.TOP3.Command.Valid,numeral 4]
  apply (f.imp b).introduce (n := num 4)
  intro w y step hit
  obtain ⟨x,hx⟩ := get w (varLow hc)
  obtain ⟨z,hz⟩ := get w (varLow a)
  have eq := compareRows g hd f (argL b) ik jk hx hz hit.1.2 step
  exact (signs L p v hd _).reject.clash (eqYes g hd (argR b) hx hz eq) hit.2

theorem extensionality (hc : lt (num B.ZAx.ext.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 7) (num B.ZAx.ext.form.code) := by
  have eq : (num B.ZAx.ext.form.code : M) = extCode (num 0) (num 1) (num 2) :=
    H6.Free.extLabel
  rw [eq] at hc ⊢
  intro u v' path bad
  exact extensional g hd f hc
    (fun z => (show (0 : Nat) ≠ 2 by decide) (num_inj.mp z))
    (fun z => (show (1 : Nat) ≠ 2 by decide) (num_inj.mp z)) path bad

#print axioms extensionality
end LTF.TOP3.Command.Names
