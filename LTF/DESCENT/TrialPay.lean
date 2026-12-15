import LTF.DESCENT.TrialBook

/-! All signs of all internally indexed queries below the cutoff
are read at two successive points of one trial. The retained suffix
is available for the original validity tests after all decisions. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}
open LTF.LA2.Checker (quant)
open LTF.TOP2
variable {A : M → Sign (frame L p d)}
variable {atom : M → M → Prop}

structure Score (atom : M → M → Prop) (v : M) (hd : lt d H)
    (k n u : M) (w z endPt : Scene L p d) : Prop where
  good : Good L (Env.edit p d) atom v d
  room : le (fresh k) d
  step : Point.Step (num 1) w z
  tail : Point.Step n z endPt
  small : lt u (pow (num 2) k)
  signs : Price.Signed (yes (tests L (Env.slots p d) v hd))
    (no (tests L (Env.slots p d) v hd)) (ask (tests L (Env.slots p d) v hd)) w z k u

theorem pay {X : M} {C : Chain T h H l X}
    (g : Good C.series (Env.edit p d) atom v d) (hd : lt d H)
    (extra : lt (S d) H) (room : le (fresh k) d)
    (len : le (Price.cost k n) l) (seed : P.ok (C.series.col (num 0) (num 0)) r) :
    ∃ (u : M) (w z endPt : Scene C.series p d), Score atom v hd k n u w z endPt := by
  let A := tests C.series (Env.slots p d) v hd
  obtain ⟨_,seed',_⟩ := Env.seed p d seed
  obtain ⟨w₀,w₁,path,_⟩ := Point.start C.series (Env.slots p d) seed' len
  let B := ordinary (C := C) g hd room
  have dp := (installed (C := C) g hd room).definablePaid
  have pos : ∀ i, lt i k → Price.Persists (frame C.series p d).Step (yes A i) := by
    intro i _ x y run h q e t
    exact (A q).pos.stable (atStep e run) (h q e t)
  have neg : ∀ i, lt i k → Price.Persists (frame C.series p d).Step (no A i) := by
    rintro i _ x y run ⟨q,e,rfl,h⟩
    exact ⟨q,e,rfl,(A q).neg.stable (atStep e run) h⟩
  have req : ∀ i, lt i k → Price.Persists (frame C.series p d).Step (ask A i) := by
    intro i _ x y run
    exact (counter A i).stable run
  obtain ⟨_,w,z,endPt,_,u,_,step,tail,_,_,_,small,signs,_⟩ := B.payWith
    (n := n) (offers g hd extra room) dp (fun step => Point.split step) (fun _ _ => trivial)
    pos neg req (noClash _) (askClash g hd room)
    (by intro a ha w z step; exact recover g hd room a ha step) ⟨w₀,w₁,path,trivial⟩
  exact ⟨u,w,z,endPt,g,room,step,tail,small,signs⟩

namespace Score
variable {endPt : Scene L p d} {hd : lt d H}
    (Sg : Score atom v hd k n u w z endPt)
include Sg

theorem pos (r : lt (pair q e) k) :
    bit u (pair q e) ↔ (tests L (Env.slots p d) v hd q).pos (atEnv e z) :=
  (Sg.signs.last _ r).1.trans yesAt

theorem neg (r : lt (pair q e) k) :
    ¬ bit u (pair q e) ↔ (tests L (Env.slots p d) v hd q).neg (atEnv e z) :=
  (Sg.signs.last _ r).2.trans noAt

theorem beforePos (r : lt (pair q e) k) :
    bit u (pair q e) ↔ (tests L (Env.slots p d) v hd q).pos (atEnv e w) :=
  (Sg.signs.middle _ r).1.trans yesAt

theorem beforeNeg (r : lt (pair q e) k) :
    ¬ bit u (pair q e) ↔ (tests L (Env.slots p d) v hd q).neg (atEnv e w) :=
  (Sg.signs.middle _ r).2.trans noAt

theorem value (r : lt (pair q e) k)
    (test : LTF.TOP3.Command.Valid (Test.top (frame L p d)) (tests L (Env.slots p d) v hd) n q) :
    bit u (pair q e) := by
  apply Classical.byContradiction
  exact fun h => test (atStep e Sg.tail) ⟨trivial,(Sg.neg r).mp h⟩

theorem valid (r : lt (pair q e) k) (cheap : le m n)
    (test : LTF.TOP3.Command.Valid (Test.top (frame L p d)) (tests L (Env.slots p d) v hd) m q) :
    bit u (pair q e) :=
  Sg.value r (Closes.weaken test cheap)

end Score
#print axioms pay
#print axioms Score.valid
end LTF.DESCENT.Trial
