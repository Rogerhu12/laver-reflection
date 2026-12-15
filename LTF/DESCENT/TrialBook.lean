import LTF.DESCENT.TrialRows
import LTF.DESCENT.TrialOffer

/-! A single arithmetic description of the two ways of reading the
negative sign, with the same underlying range of windows. -/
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

theorem rowPos (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (low : lt q d) (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    AtRow (Pos v) d b q e (addr w.time j w.arg) ↔
      (tests L (Env.slots p d) v hd q).pos (atEnv e w) :=
  atRowAddr.trans (g.pos hd low (atEnv e w) row src).symm

theorem rowNeg (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (low : lt q d) (row : Row T h j) (src : w.col = image T j (L.col w.time)) :
    AtRow (Neg v) d b q e (addr w.time j w.arg) ↔
      (tests L (Env.slots p d) v hd q).neg (atEnv e w) :=
  atRowAddr.trans (g.negative hd low (atEnv e w) row src).symm

theorem posAt (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) (row : Row T h j) (src : w.col = image T j (L.col w.time))
    (ha : lt a k) :
    PosRow v d b a (addr w.time j w.arg) ↔ yes (tests L (Env.slots p d) v hd) a w := by
  have below {q e : M} (eq : a = pair q e) : lt q d := lowCode (e := e) (by rwa [← eq]) room
  constructor
  · exact fun t q e eq => (rowPos g hd (below eq) row src).mp (t q e eq)
  exact fun t q e eq => (rowPos g hd (below eq) row src).mpr (t q e eq)

theorem negAt (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) (row : Row T h j) (src : w.col = image T j (L.col w.time))
    (ha : lt a k) :
    NegRow v d b a (addr w.time j w.arg) ↔ no (tests L (Env.slots p d) v hd) a w := by
  constructor
  · rintro ⟨q,e,rfl,t⟩
    exact ⟨q,e,rfl,(rowNeg g hd (lowCode ha room) row src).mp t⟩
  rintro ⟨q,e,rfl,t⟩
  exact ⟨q,e,rfl,(rowNeg g hd (lowCode ha room) row src).mpr t⟩

theorem askAtRow (g : Good L (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) (row : Row T h j) (src : w.col = image T j (L.col w.time))
    (ha : lt a k) :
    AskRow v d b a (addr w.time j w.arg) ↔ ask (tests L (Env.slots p d) v hd) a w := by
  constructor
  · rintro (⟨q,e,rfl,n,t⟩ | ⟨i,q,e,f,rfl,r,t⟩)
    · exact .inl ⟨q,e,rfl,n,(rowNeg g hd (lowCode ha room) row src).mp t⟩
    exact .inr ⟨i,q,e,f,rfl,r,(rowNeg g hd (subLow (lowCode ha room)) row src).mp t⟩
  rintro (⟨q,e,rfl,n,t⟩ | ⟨i,q,e,f,rfl,r,t⟩)
  · exact .inl ⟨q,e,rfl,n,(rowNeg g hd (lowCode ha room) row src).mpr t⟩
  exact .inr ⟨i,q,e,f,rfl,r,(rowNeg g hd (subLow (lowCode ha room)) row src).mpr t⟩

variable {X : M} {C : Chain T h H l X}

noncomputable def ordinary (g : Good C.series (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) :
    Price.Book (frame C.series p d).Step (fun _ => True)
      (yes (tests C.series (Env.slots p d) v hd)) (no (tests C.series (Env.slots p d) v hd)) k :=
  let B := signBook (c := C) g hd (le_refl _) (Env.liftFinite p d).dom
  { code := B.code
    window := B.window
    pos := PosRow v d b
    neg := NegRow v d b
    windowDef := B.windowDef
    posDef := posDef v d b
    negDef := negDef v d b
    realize := B.realize
    locate := B.locate
    posAt := by
      rintro w x ⟨j,hj,hc,rfl⟩ a ha
      exact posAt g hd room hj hc ha
    negAt := by
      rintro w x ⟨j,hj,hc,rfl⟩ a ha
      exact negAt g hd room hj hc ha }

noncomputable def installed (g : Good C.series (Env.edit p d) atom v d) (hd : lt d H)
    (room : le (fresh k) d) :
    Price.Book (frame C.series p d).Step (fun _ => True)
      (yes (tests C.series (Env.slots p d) v hd)) (ask (tests C.series (Env.slots p d) v hd)) k :=
  let B := ordinary (C := C) g hd room
  { code := B.code
    window := B.window
    pos := B.pos
    neg := AskRow v d b
    windowDef := B.windowDef
    posDef := B.posDef
    negDef := askDef v d b
    realize := B.realize
    locate := B.locate
    posAt := B.posAt
    negAt := by
      rintro w x ⟨j,hj,hc,rfl⟩ a ha
      exact askAtRow g hd room hj hc ha }

#print axioms ordinary
#print axioms installed
end LTF.DESCENT.Trial
