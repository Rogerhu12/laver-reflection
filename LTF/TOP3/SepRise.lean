import LTF.TOP3.SepCode

/-! At a fixed limit block, every current member has a strictly
larger member at the next time. The outer all test handles new
assignments after moving the column as well. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command LTF.TOP3.Command.Names
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord mem comparable ord_inj mem_ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v x i j k a u r b n y m : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

theorem fixedOrd (b : lt i h) (hs : lt h s) (row : Row T h j) (k : M) :
    push s t j (ord i k) = ord i k := by
  have q := lt_trans b hs
  exact push_eq (ordMove ((T.graph row.small _ _).mpr ⟨q,q,row.fix _ b⟩) _)

theorem counter {u : World L p d} {q : M} {n : Nat}
    (hd : lt d H)
    (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
    (low : lt (quant i q) d) (path : (frame L p d).Step (num (n+1)) w z)
    (hit : (edits T p d).under i w u)
    (bad : ∀ {y}, (frame L p d).Step (num n) u y → (signs L p v hd q).neg y) :
    (signs L p v hd (quant i q)).neg z := by
  obtain ⟨b,e,last⟩ := Frame.numeral (k := n) path
  obtain ⟨y,k,r⟩ := lift e hit
  obtain ⟨K,t⟩ := f.all low
  exact (signs L p v hd _).reject.now (P := K) t.rejects.clash last
    ((t.read trivial).mpr ⟨y,r,trivial,bad k⟩)

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem produce (low : lt (existsC u (conj (holds u a) (holds r u))) d)
    (au : a ≠ u) (ru : r ≠ u)
    (A : Load w a (ord i (num 0))) (B : Load w r x)
    (incl : mem x (ord i (num 0))) (path : (frame L p d).Step (num 5) w z) :
    (signs L p v hd (existsC u (conj (holds u a) (holds r u)))).pos z := by
  obtain ⟨j,k,rfl,m⟩ := mem_ord.mp incl
  have ji : lt j i := Or.resolve_right m (fun e => not_lt_zero _ e.2)
  obtain ⟨y,first,tail⟩ := Frame.parts (i := 1) (j := 4) path
  have hm := later first
  have old := B.ok.2.ordBound
  have next : Depth (S (w.col (num 0))) (S (w.col (num 0))) (ord j (S k)) :=
    ordFits _ (lt_trans old.1 (lt_succ_self _)) old.2.next
  have ok : Ok s (y.col (num 0)) (ord j (S k)) :=
    ⟨y.front.bound (zero_le _),next.mono hm hm⟩
  obtain ⟨v',hit,put⟩ := install y (exLow low).1 ok
  apply f.exLater (k := 2) low tail hit
  intro q e
  have h := (exLow low).2
  exact f.andYes h e
    (memYes g hd (conjLow h).1 put ((A.stable first).alt hit au) (comparable.mpr (.inl ji)))
    (memYes g hd (conjLow h).2 ((B.stable first).alt hit ru) put
      (comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩)))

theorem riseYes (low : lt (rise a r u) d) (ar : a ≠ r) (au : a ≠ u) (ru : r ≠ u)
    (ih : lt i h) (A : Load w a (ord i (num 0))) (path : (frame L p d).Step (num 7) w z) :
    (signs L p v hd (rise a r u)).pos z := by
  let D := constant L p d a (ord i (num 0)) (fun _ hs r => fixedOrd ih hs r _)
  apply f.allYes (k := 6) (D := D) low path A
  intro y c m e q hit
  have lit : Load y a (ord i (num 0)) := q
  have act := lit.alt hit ar
  obtain ⟨x,put⟩ := get c (varLow low)
  obtain ⟨b',step,last⟩ := Frame.parts (i := 5) (j := 1) e
  by_cases pos : mem x (ord i (num 0))
  · exact (f.imp (subLow low)).right last
      (produce g hd f (argR (subLow low)) au ru act put pos step)
  · exact (f.imp (subLow low)).left last
      ((signs L p v hd _).neg.stable step (memNo g hd (argL (subLow low)) put act pos))

#print axioms riseYes
end LTF.TOP3.Sep
