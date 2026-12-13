import LTF.D.Mark

/-! The source data are now read from four actual columns L,U,R,V.
Separation, transport at the marks and the two qualifying witnesses
are consequences of the edge and movement tests. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (column edge Fields)

variable {n : Nat} {Γ : Context n} {H s U i j x : Term n}

theorem reindex (h : Proof Γ (readF s U i x)) (e : Proof Γ (.eq i j)) :
    Proof Γ (readF s U j x) := by
  have k := Proof.replace (readF s.lift U.lift (var 0) x.lift) e
  simp only [Form.inst, readSub, Term.sub, unplug] at k
  exact k h

theorem lastStrict (f : Fields n) (h : Proof Γ f.facts) :
    Proof Γ (.lt f.w.prev f.w.base) := by
  have e := h.fst.snd.snd
  have lt := rightLt (selfNext f.predH) e
  have r := h.snd.snd.fst
  exact adjacentLt h.snd.snd.snd.fst lt r.fst (reindex r.snd.fst (sym e))

def endsAt (H s U a t : Term n) :=
  Form.and (column H s U) (.and (readF s U (num 0) a) (readF s U H t))

theorem headLt (H s U a t : Term n) (h : Proof Γ (endsAt H s U a t))
    (ht : Proof Γ (.lt (num 5) H)) : Proof Γ (.lt a t) :=
  beforeTop h.fst h.snd.snd (numeralBound 0 5 (by decide) ht) h.snd.fst

def sourceBand (w : Window n) (L : Term n) (u : Band n) :=
  Form.and (endsAt w.H w.s L u.p u.markTop)
    (.and (endsAt w.H w.s u.U u.a u.cap)
      (.and (edge w.H w.s w.M L u.U) (edge w.H w.s w.M u.U w.T)))

theorem makeInput (w : Window n) (L : Term n) (u : Band n)
    (hi : Proof Γ (.lt (num 5) w.H)) (h : Proof Γ (sourceBand w L u)) :
    Proof Γ (bandInput w u) := by
  have a := h.fst
  have c := h.snd.fst
  have gap := edgeGap h.snd.snd.fst a.snd.snd c.snd.fst
  have k := edgeWitnesses h.snd.snd.snd c.snd.fst
  exact .pair (headLt _ _ _ _ _ a hi) (.pair gap
    (.pair c.fst (.pair c.snd.fst (.pair c.snd.snd k))))

def configuration (f : Fields n) (L R : Term n) : Form n :=
  let w := f.w
  .and f.facts (.and (sourceBand w L w.left) (.and (sourceBand w R w.right)
    (.and (edge w.H w.s w.M f.B L)
      (.and (edge w.H w.s w.M w.left.U R)
        (.and (readF w.s w.T (num 0) w.t) (fullJump w L R))))))

theorem gaps (f : Fields n) (L R : Term n) (h : Proof Γ (configuration f L R)) :
    Proof Γ f.w.separated := by
  have left := h.snd.fst
  have right := h.snd.snd.fst
  have k := h.snd.snd.snd
  have a := edgeGap k.fst h.fst.snd.snd.fst.snd.fst left.fst.snd.fst
  have b := edgeGap k.snd.fst left.snd.fst.snd.snd right.fst.snd.fst
  have c := edgeGap right.snd.snd.snd right.snd.fst.snd.snd k.snd.snd.fst
  exact .pair (lastStrict f h.fst) (.pair a (.pair b c))

theorem fromEdges (f : Fields n) (L R : Term n) (h : Proof Γ (configuration f L R)) :
    Proof Γ (initial f.w) := by
  have l := h.snd.fst
  have r := h.snd.snd.fst
  have hi := h.fst.fst.fst
  have k := h.snd.snd.snd.snd.snd
  have j := jump f.w L R k.snd l.fst.snd.fst r.fst.snd.fst
  have t : Proof Γ (.lt f.w.t f.w.s) := k.fst.fst
  exact .pair hi (.pair (gaps f L R h) (.pair (makeInput f.w L f.w.left hi l)
    (.pair (makeInput f.w R f.w.right hi r) (.pair j (.pair k.fst t)))))

end LTF.D.Internal.Coordinates
