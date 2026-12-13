import LTF.LT3.Templates

/-! T20–T27. Keep the entire T04 chain with its PA list and expose
its actual zeroth digit under the four additional binders. No equality
between the history code and the set graph is used. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.F.Internal (skip)
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.A.Outer (wk)

set_option maxRecDepth 4096

def digits : Form 15 :=
  .and (I.Trial.read (.var 0) (.var 7) (.var 6)) (.and (Top.first a) (Top.chain a))

/-- In the inner scope the names are h,a₀,z,f,D,e,W,V,r,l,K,m,…
The list h still certifies every successor below m. -/
def trace : Form 18 :=
  .ex (.and (skip (skip (skip (skip digits))))
    (I.Trial.read (.var 0) (.num 0) (.var 2)))

def omegaCtx (Δ : Context 14) : Context 18 := trace :: Top.raised Δ 4

variable {Δ : Context 14}

/-- Expose the zeroth digit without changing the last digit or
reselecting the chain. This part works for arbitrary D, f and a₀. -/
theorem traceAt {M : Type} [Ops M] [IsPA M] (ρ : Fin 14 → M)
    (h : sat ρ (Top.name a)) (d f x : M) :
    ∃ z, sat (ext x (ext z (ext f (ext d ρ)))) trace := by
  change sat ρ (.ex digits) at h
  obtain ⟨u,hu⟩ := (sat_ex ..).mp h
  have first : sat (ext u ρ) (Top.first a) :=
    ((sat_and ..).mp ((sat_and ..).mp hu).2).1
  obtain ⟨z,hz⟩ := (sat_ex ..).mp first
  have read := ((sat_and ..).mp hz).1
  rw [sat_read] at read
  refine ⟨z,?_⟩
  rw [trace,sat_ex]
  refine ⟨u,?_⟩
  rw [sat_and,I.sat_skip,I.sat_skip,I.sat_skip,I.sat_skip,sat_read]
  exact ⟨hu,read⟩

theorem t20 (history : Proof Δ (Top.name a)) : Proof Δ (hide 14 4 trace) := by
  apply I.consequence
  intro M _ _ ρ ctx
  obtain ⟨z,hz⟩ := traceAt ρ (soundCtx history ρ ctx)
    (pair (num 0) (S (ρ 6))) (ρ 0) bottom
  simp only [hide,sat_ex]
  exact ⟨pair (num 0) (S (ρ 6)),ρ 0,z,bottom,hz⟩

/-- Read both endpoints and all consecutive PA digits, with one
code throughout and no default value at a missing position. -/
def actualDigits : Form 18 :=
  .ex (.and (I.Trial.read (.var 0) (.num 0) (.var 2))
    (.and (I.Trial.read (.var 0) (.var 11) (.var 10))
      (.all (.imp (.lt (.var 0) (.var 12)) (.ex (.ex
        (.and (I.Trial.read (.var 3) (.var 2) (.var 1))
          (I.Trial.read (.var 3) (Laver.Arith.next (.var 2)) (.var 0)))))))))

theorem readTrace : Proof [trace] actualDigits := by
  apply I.consequence
  intro M _ _ σ ctx
  have h : sat σ trace := ctx _ (.head _)
  rw [trace,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  rw [sat_and,skip,sat_sub,skip,sat_sub,skip,sat_sub,skip,sat_sub] at hu
  obtain ⟨ds,z⟩ := hu
  rw [digits,sat_and,sat_read,sat_and,Top.chain,sat] at ds
  rw [actualDigits,sat_ex]
  refine ⟨u,?_⟩
  rw [sat_and,sat_and,sat_read,sat_read]
  rw [sat_read] at z
  refine ⟨z,ds.1,?_⟩
  intro i lt
  obtain ⟨x,hx⟩ := (sat_ex ..).mp (ds.2.2 i lt)
  obtain ⟨y,hy⟩ := (sat_ex ..).mp hx
  rw [sat_and,sat_read,sat_and,sat_read] at hy
  simp only [sat_ex,sat_and,sat_read]
  exact ⟨x,y,hy.1,hy.2.1⟩

theorem zeroLength : Proof [trace] (.imp (.eq (.var 10) (.num 0)) (.eq (.var 1) (.var 9))) := by
  apply I.consequence
  intro M _ _ σ ctx hz
  have h := soundCtx readTrace σ ctx
  rw [actualDigits,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  rw [sat_and,sat_read,sat_and,sat_read] at hu
  have first : Gets u (num 0) (σ 1) := hu.1
  have last : Gets u (σ 10) (σ 9) := hu.2.1
  change σ 10 = num 0 at hz
  rw [hz] at last
  exact gets_unique first last

/-- The two positive projections below have no joint model, even
separately. The T10 input allowed by the blueprint already entails
a graph entry in the same empty membership relation. -/
private theorem fromSource (rank : Proof Δ (Top.sourceRank a)) (p : Form 18) :
    Proof (omegaCtx Δ) p := by
  have deny : Proof Δ (.neg (Top.sourceRank a)) :=
    noSource.weak (by intro b hb; simp at hb)
  have pos : Proof (omegaCtx Δ) (Top.sourceRank a).lift.lift.lift.lift :=
    (wk (wk (wk (wk rank)))).more trace
  have neg : Proof (omegaCtx Δ) (.neg (Top.sourceRank a).lift.lift.lift.lift) :=
    (wk (wk (wk (wk deny)))).more trace
  exact .reductio (q := (Top.sourceRank a).lift.lift.lift.lift) (pos.more _) (neg.more _)

theorem t25 (rank : Proof Δ (Top.sourceRank a)) :
    Proof (omegaCtx Δ) (Top.initialEntry a) := fromSource rank _

theorem t26 (rank : Proof Δ (Top.sourceRank a)) :
    Proof (omegaCtx Δ) (Top.moved a) := fromSource rank _

theorem critical (history : Proof Δ (Top.name a)) (rank : Proof Δ (Top.sourceRank a)) :
    Top.RunProof a Δ :=
  ⟨trace,t20 history,t21,t22,t23,t24,t25 rank,t26 rank,t27⟩

/-- A genuine interpretation of this run is impossible, regardless
of how one chooses the trace or attempts to establish T25. -/
theorem rejectRun : Proof [] (.neg (hide 14 4 (Top.run a))) := by
  apply I.consequence
  intro M _ _ ρ _ h
  simp only [hide,sat_ex] at h
  obtain ⟨d,f,z,x,run⟩ := h
  let σ := ext x (ext z (ext f (ext d ρ)))
  have ctx : SatCtx σ [] := by simp [SatCtx]
  have first : Proof [Top.run a] (Top.initialEntry a) :=
    (Proof.here (Top.run a) []).snd.snd.snd.snd.fst
  exact sound noEntry σ (soundCtx first σ (ctx.cons run))

/-- The choice of trace cannot remove the obstruction. -/
theorem runIff : Top.RunProof a Δ ↔ Proof Δ (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · intro h
    apply I.consequence
    intro M _ _ ρ ctx
    exact (sound rejectRun ρ (soundCtx (Top.criticalPart a h) ρ ctx)).elim
  · intro bad
    have derive (p : Form 14) : Proof Δ p :=
      .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (bad.more _)
    exact critical (derive _) (derive _)

end LTF.LT3
