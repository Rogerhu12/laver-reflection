import LTF.D.Six

/-! Two marked prefixes. The auxiliary top coordinates are inputs to
the construction, not coordinates of either output cell. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Band (n : Nat) where
  p : Term n
  markTop : Term n
  U : Term n
  a : Term n
  b : Term n
  c : Term n
  d : Term n
  e : Term n
  f : Term n
  cap : Term n

variable {n : Nat} {Γ : Context n}

def Band.code (u : Band n) :=
  consT u.p (consT u.a (consT u.b (consT u.c (consT u.d (consT u.e (consT u.f (num 0)))))))

def Band.digits (u : Band n) (s : Term n) : Form n :=
  .and (readF s u.U (num 0) u.a) (.and (readF s u.U (num 1) u.b)
    (.and (readF s u.U (num 2) u.c) (.and (readF s u.U (num 3) u.d)
      (.and (readF s u.U (num 4) u.e) (readF s u.U (num 5) u.f)))))

def Band.inc (u : Band n) : Form n :=
  .and (.lt u.a u.b) (.and (.lt u.b u.c) (.and (.lt u.c u.d)
    (.and (.lt u.d u.e) (.lt u.e u.f))))

theorem spanLt {u : Band n} (h : Proof Γ u.inc) : Proof Γ (.lt u.a u.f) :=
  ltTrans h.fst (ltTrans h.snd.fst (ltTrans h.snd.snd.fst
    (ltTrans h.snd.snd.snd.fst h.snd.snd.snd.snd)))

def Band.dataF (u : Band n) (H s M T : Term n) : Form n :=
  .and (.lt u.p u.markTop) (.and (.lt u.markTop u.a)
    (.and u.inc (.and (.lt u.f u.cap) (.and (u.digits s) (witnessesF H s M u.a u.U T)))))

def Band.cellF (u : Band n) (s M base T t : Term n) : Form n :=
  .and (.lt base u.p) (.and (.lt u.p u.a) (.and u.inc (.and (.lt u.f t)
    (.and (u.digits s) (eligibleF s M base u.a u.U T)))))

variable {H s M T t base : Term n} {u : Band n}

theorem markCap (h : Proof Γ (u.dataF H s M T)) : Proof Γ (.lt u.p u.cap) :=
  ltTrans (ltTrans h.fst h.snd.fst) (ltTrans (spanLt (u := u) h.snd.snd.fst) h.snd.snd.snd.fst)

theorem makeCell (hH : Proof Γ (.lt (num 5) H)) (h : Proof Γ (u.dataF H s M T))
    (hb : Proof Γ (.lt base u.p)) (ht : Proof Γ (.lt u.cap t)) :
    Proof Γ (u.cellF s M base T t) := by
  have gap := ltTrans h.fst h.snd.fst
  have last := ltTrans h.snd.snd.snd.fst ht
  have elig := takeSix hH (ltTrans hb gap) h.snd.snd.snd.snd.snd
  exact .pair hb (.pair gap (.pair h.snd.snd.fst
    (.pair last (.pair h.snd.snd.snd.snd.fst elig))))

structure Window (n : Nat) where
  H : Term n
  s : Term n
  M : Term n
  T : Term n
  t : Term n
  prev : Term n
  base : Term n
  P : Term n
  left : Band n
  right : Band n

namespace Window

def moveBody (w : Window n) : Form (n+1) :=
  hitF w.s.lift w.M.lift w.P.lift w.left.U.lift w.right.U.lift (var 0)

def separated (w : Window n) : Form n :=
  .and (.lt w.prev w.base) (.and (.lt w.base w.left.p)
    (.and (.lt w.left.cap w.right.p) (.lt w.right.cap w.t)))

def jump (w : Window n) : Form n :=
  .and (.lt w.P (two w.s)) (.and (fixesF w.s w.M w.P w.left.p)
    (.and (actionF w.s w.M w.P w.left.p w.right.p) (below w.H w.moveBody)))

def input (w : Window n) : Form n :=
  .and (.lt (num 5) w.H) (.and w.separated
    (.and (w.left.dataF w.H w.s w.M w.T) (.and (w.right.dataF w.H w.s w.M w.T)
      (.and w.jump (.and (readF w.s w.T (num 0) w.t) (.lt w.t w.s))))))

def cells (w : Window n) : Form n :=
  .and (w.left.cellF w.s w.M w.base w.T w.t)
    (.and (w.right.cellF w.s w.M w.base w.T w.t) (.lt w.left.f w.right.p))

def sends (w : Window n) : Form n :=
  .and (.lt w.P (two w.s))
    (.and (fixesF w.s w.M w.P (Laver.Arith.next w.base))
      (.and (fixesF w.s w.M w.P w.left.p)
        (.and (actionF w.s w.M w.P w.left.p w.right.p)
          (below (Laver.Arith.next (num 5)) w.moveBody))))

def result (w : Window n) : Form n :=
  .and (fitsZeroF w.prev w.t) (.and w.cells (.and w.sends
    (.and (readF w.s w.T (num 0) w.t) (.lt w.t w.s))))

def pairCode (w : Window n) := consT w.left.code (consT w.right.code (num 0))

theorem extract (w : Window n) (h : Proof Γ w.input) : Proof Γ w.result := by
  have hh : Proof Γ (.lt (num 5) w.H) := h.fst
  have b : Proof Γ w.separated := h.snd.fst
  have l : Proof Γ (w.left.dataF w.H w.s w.M w.T) := h.snd.snd.fst
  have r : Proof Γ (w.right.dataF w.H w.s w.M w.T) := h.snd.snd.snd.fst
  have j : Proof Γ w.jump := h.snd.snd.snd.snd.fst
  have lp := b.snd.fst
  have sep := b.snd.snd.fst
  have tail := b.snd.snd.snd
  have rp := ltTrans (ltTrans lp (markCap l)) sep
  have rt := ltTrans (markCap r) tail
  have lt := ltTrans sep rt
  have z := fitsZero b.fst (ltTrans rp rt)
  have pair : Proof Γ w.cells := .pair (makeCell hh l lp lt)
    (.pair (makeCell hh r rp tail) (ltTrans l.snd.snd.snd.fst sep))
  have f : Proof Γ (fixesF w.s w.M w.P (Laver.Arith.next w.base)) :=
    .mp (.mp (restrictImp w.base w.left.p (fixBody w.s w.M w.P)).closed lp) j.snd.fst
  have p : Proof Γ (below (Laver.Arith.next (num 5)) w.moveBody) :=
    .mp (.mp (restrictImp (num 5) w.H w.moveBody).closed hh) j.snd.snd.snd
  have m : Proof Γ w.sends := .pair j.fst (.pair f (.pair j.snd.fst (.pair j.snd.snd.fst p)))
  exact .pair z (.pair pair (.pair m h.snd.snd.snd.snd.snd))

theorem derive (w : Window n) :
    PA (close (.imp w.input (bundled w.pairCode w.result))) :=
  closeProof (.intro (bundle w.pairCode (w.extract (.here _ _))))

/-- Slots 0..9 and 10..19 store the right and left band, respectively.
Slots 20..27 store P, base, predecessor, t, T, table code, level, height. -/
def slots : Window 28 :=
  ⟨var 27, var 26, var 25, var 24, var 23, var 22, var 21, var 20,
   ⟨var 19,var 18,var 17,var 16,var 15,var 14,var 13,var 12,var 11,var 10⟩,
   ⟨var 9,var 8,var 7,var 6,var 5,var 4,var 3,var 2,var 1,var 0⟩⟩

def sentence := close (.imp slots.input (bundled slots.pairCode slots.result))

theorem proof : PA sentence := derive slots

end Window
end LTF.D.Internal
