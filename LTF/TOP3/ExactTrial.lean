import LTF.TOP3.Adjoin

/-! T3-R. One test after appending a real zeroth instance, with an
arbitrary internal direct proof, and the original arithmetic target.
The failed ordinary origin, if present, is on the *unextended* tape.
The other two acceptance branches are not assumed to be direct. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.TOP3.Retape
variable {M : Type} [Ops M] [IsPA M] {b a d w q : M}

def zrow (M : Type) [Ops M] := single (num 0 : M) (num (ground 0).code)

theorem zeroDirect : Direct (zrow M) (num (ground 0).code) := by
  have ht := sound (B.Raw.scan_num
    ((B.Prf_code B.TE (tail 0) (ground 0)).trans (tailChecks 0))) (M := M) Fin.elim0
  rw [satGraph] at ht
  rw [zrow,← numeralSingle]
  exact ht

def extendTape (d w : M) := joinTape d w (zrow M)

theorem widthExists (h : Direct d q) : ∃ w, Tight d w := by
  obtain ⟨w,hw,_⟩ := appendDirect h (scanOut (zeroDirect (M := M))).1
  exact ⟨w,hw⟩

theorem withZero (h : Direct d q) (width : Tight d w) :
    Checked (extendTape d w) q ∧ ∃ i, Drops (extendTape d w) i (zrow M) := by
  obtain ⟨ok,row⟩ := appendAt h width (scanOut (zeroDirect (M := M))).1
  exact ⟨directChecked ok,row⟩

/-- The new query length is computed on the extended proof. -/
theorem countAt (b a d w : M) :
    val (args b a (extendTape d w)) H6.Time.count =
      add (add (extendTape d w) (num 323)) (add b a) := rfl

theorem atTrial (src : Source b a q) (h : Direct d q) (width : Tight d w)
    (bad : ¬ sat (args b a d) I.datum.truth) :
    Host (args b a (extendTape d w)) ↔ Test (args b a (extendTape d w)) := by
  constructor
  · intro host
    obtain ⟨r,hf⟩ := Host.failedAtCount _ host
    exact ⟨r,((sat_and ..).mp hf).1⟩
  · intro test
    apply hostOfTest _ ((accepted_iff ..).mpr ⟨q,src,(withZero h width).1⟩) test
    exact fun yes => bad ((truth_iff ..).mpr ((truth_iff ..).mp yes))

private theorem outside {x y j : M} (hit : Drops (zrow M) j (pair x y))
    (less : lt (pair x (num 0)) (zrow M)) : False := by
  rcases zero_or_succ j with rfl|⟨i,rfl⟩
  · have e := drops_zero.mp hit
    have eq : y = num 0 := (pair_inj e).2
    rw [eq] at e
    rw [e] at less
    exact lt_irrefl _ less
  · have d : Drops (num 0) i (pair x y) := drops_cons_iff.mp hit
    rcases lt_succ.mp d.2.1 with l|e
    · exact not_lt_zero _ l
    · exact nonzero _ _ e

theorem originalRow {x y i : M} (h : Direct d q) (width : Tight d w)
    (hit : Drops (extendTape d w) i (pair x y))
    (less : lt (pair x (num 0)) (zrow M)) :
    ∃ p, Drops d i (pair x p) := by
  rcases splitRow (scanOut h).1 width hit with ⟨j,e⟩|old
  · exact (outside e less).elim
  · exact old

theorem originalFailure (h : Direct d q) (width : Tight d w)
    (bad : Smaller (extendTape d w) (zrow M)) : Smaller d (zrow M) := by
  obtain ⟨i,c,o,v,hit,tag,less,rest⟩ := bad
  obtain ⟨p,e⟩ := originalRow h width hit less
  exact ⟨i,c,o,p,e,tag,less,rest⟩

theorem directObstruction (hi : FixedHigh) (src : Source b a q) (h : Direct d q)
    (width : Tight d w) (test : Test (args b a (extendTape d w)))
    (bad : ¬ sat (args b a d) I.datum.truth) :
    Smaller d (zrow M) := by
  obtain ⟨i,row⟩ := (withZero h width).2
  exact originalFailure h width (high_iff_smaller.mp hi M _
    ((atTrial src h width bad).mpr test) _ _ i _ (tailOk 0) row)

theorem directReflection (clean : CleanHosts) (src : Source b a q) (h : Direct d q)
    (width : Tight d w) (test : Test (args b a (extendTape d w))) :
    sat (args b a d) I.datum.truth := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,row⟩ := (withZero h width).2
  exact clean M _ ((atTrial src h width bad).mpr test) _ _ i _ (tailOk 0) row

#print axioms atTrial
#print axioms directObstruction
#print axioms directReflection
end LTF.TOP3.High
