import LTF.TOP2.LanguageDispatchPA
import LTF.TOP2.BranchDemand

/-!
# Price decisions at the original command addresses

The window, point code, signs and reserved suffix all belong to the
given book. The prefix induction uses negative instances at universal
addresses. After the two common steps it reads back both ordinary
signs and the negative instance in the same book at a single point.
-/
namespace LTF.TOP2.Branch.Raw
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open Price (Book Persists Exclusive)
variable {M W : Type} [Ops M] {ps : List Fm}
    {step : M → W → W → Prop} {P : W → Prop} {pos neg : M → W → Prop}
    {d k n : M}

private theorem positiveDef {p : M → M → Prop} (dp : Definable₂ p) :
    Definable₂ (positive ps p) := by
  unfold Definable₂ positive
  apply dp_all
  exact dp_imp (app₂ (Dispatch.cmdDef ps) (dt_var 1) (dt_var 0))
    (app₂ dp (dt_var 0) (dt_var 2))

private theorem negativeDef {p : M → M → Prop} (dp : Definable₂ p) :
    Definable₂ (negative ps p) := by
  unfold Definable₂ negative
  apply dp_ex
  exact dp_and (app₂ (Dispatch.cmdDef ps) (dt_var 1) (dt_var 0))
    (app₂ dp (dt_var 0) (dt_var 2))

private theorem requestDef {p : M → M → Prop} (dp : Definable₂ p) :
    Definable₂ (request ps p) := by
  unfold Definable₂ request
  apply dp_or
  · apply dp_and
    · apply dp_not
      apply dp_ex
      exact app₂ (Dispatch.instDef ps) (dt_var 1) (dt_var 0)
    · exact negativeDef (ps := ps) dp
  · apply dp_ex
    exact dp_and (app₂ (Dispatch.instDef ps) (dt_var 1) (dt_var 0))
      (app₂ dp (dt_var 0) (dt_var 2))

variable [IsPA M] (b : Book step P pos neg d)
    (ρ : Fin 8 → M) (depth : le (Demand.depth ps ρ k) d)

include depth

private theorem positiveLaw {a z : M} {w : W} (code : b.code w z) (ha : lt a k) :
    positive ps b.pos a z ↔ positive ps pos a w := by
  have law (c : M) (hc : Cmd ps a c) :=
    b.posAt code c (lt_of_lt_of_le (hc.low (ext k ρ) (.var 0) ha) depth)
  exact ⟨fun h c hc => (law c hc).mp (h c hc),fun h c hc => (law c hc).mpr (h c hc)⟩

private theorem negativeLaw {a z : M} {w : W} (code : b.code w z) (ha : lt a k) :
    negative ps b.neg a z ↔ negative ps neg a w := by
  have law (c : M) (hc : Cmd ps a c) :=
    b.negAt code c (lt_of_lt_of_le (hc.low (ext k ρ) (.var 0) ha) depth)
  exact ⟨fun ⟨c,hc,t⟩ => ⟨c,hc,(law c hc).mp t⟩,
    fun ⟨c,hc,t⟩ => ⟨c,hc,(law c hc).mpr t⟩⟩

def signedBook : Book step P (positive ps pos) (negative ps neg) k where
  code := b.code
  window := b.window
  pos := positive ps b.pos
  neg := negative ps b.neg
  windowDef := b.windowDef
  posDef := positiveDef b.posDef
  negDef := negativeDef b.negDef
  realize := b.realize
  locate := b.locate
  posAt := fun code _ hi => positiveLaw b ρ depth code hi
  negAt := fun code _ hi => negativeLaw b ρ depth code hi

def requestBook (full : ClosedInputs ps) :
    Book step P (positive ps pos) (request ps neg) k where
  code := b.code
  window := b.window
  pos := positive ps b.pos
  neg := request ps b.neg
  windowDef := b.windowDef
  posDef := positiveDef b.posDef
  negDef := requestDef b.negDef
  realize := b.realize
  locate := b.locate
  posAt := fun code _ hi => positiveLaw b ρ depth code hi
  negAt := by
    intro w z code a ha
    by_cases inst : ∃ c, Inst ps a c
    · obtain ⟨c,hc⟩ := inst
      rw [requestAt b.neg hc,requestAt neg hc]
      exact b.negAt code c (lt_of_lt_of_le (hc.low full (ext k ρ) (.var 0) ha) depth)
    · rw [requestOfAbsent b.neg inst,requestOfAbsent neg inst]
      exact negativeLaw b ρ depth code ha

theorem exclusive (clash : Exclusive pos neg d) :
    Exclusive (positive ps pos) (negative ps neg) k := by
  rintro a ha w hit ⟨c,hc,t⟩
  exact clash c (lt_of_lt_of_le (hc.low (ext k ρ) (.var 0) ha) depth) w (hit c hc) t

/-- Cost is in decision positions, while depth is a separate bound on
the actual command indices. The two sorts of indices are never equated. -/
theorem pay (full : ClosedInputs ps)
    (ticket : Price.Branches step P (positive ps pos) (request ps neg) k)
    (split : ∀ {m w v}, step (add (num 1) m) w v →
      ∃ t, step (num 1) w t ∧ step m t v)
    (keep : Persists step P)
    (keepPos : ∀ c, lt c d → Persists step (pos c))
    (keepNeg : ∀ c, lt c d → Persists step (neg c))
    (clash : Exclusive pos neg d)
    (exclude : Exclusive (positive ps pos) (request ps neg) k)
    (recover : ∀ i, lt i k → ∀ {w v}, step (num 1) w v → request ps neg i w →
      negative ps neg i v)
    (start : ∃ w v, step (Price.cost k n) w v ∧ P w) :
    ∃ w x y v z u, step (num 1) w x ∧ step (num 1) x y ∧ step n y v ∧ P y ∧
      b.window n z ∧ b.code y z ∧ lt u (pow (num 2) k) ∧
      Price.Signed (positive ps pos) (negative ps neg) (request ps neg) x y k u ∧
      (∀ i c, lt i k → Cmd ps i c → (bit u i ↔ b.pos c z) ∧ (¬ bit u i ↔ b.neg c z)) ∧
      ∀ i c, lt i k → Inst ps i c → (¬ bit u i ↔ b.neg c z) := by
  have kp : ∀ a, lt a k → Persists step (positive ps pos a) := by
    intro a ha w v e t c hc
    exact keepPos c (lt_of_lt_of_le (hc.low (ext k ρ) (.var 0) ha) depth) e (t c hc)
  have kn : ∀ a, lt a k → Persists step (negative ps neg a) := by
    rintro a ha w v e ⟨c,hc,t⟩
    exact ⟨c,hc,keepNeg c (lt_of_lt_of_le (hc.low (ext k ρ) (.var 0) ha) depth) e t⟩
  have kr : ∀ a, lt a k → Persists step (request ps neg a) := by
    rintro a ha w v e (⟨absent,t⟩|⟨c,hc,t⟩)
    · exact .inl ⟨absent,kn a ha e t⟩
    · have low := lt_of_lt_of_le (hc.low full (ext k ρ) (.var 0) ha) depth
      exact .inr ⟨c,hc,keepNeg c low e t⟩
  have dp := (requestBook b ρ depth full).definablePaid
  obtain ⟨w,x,y,v,z,u,wx,xy,yv,p,win,code,small,signs,read⟩ :=
    (signedBook b ρ depth).payWith ticket dp split keep kp kn kr
      (exclusive ρ depth clash) exclude recover start
  refine ⟨w,x,y,v,z,u,wx,xy,yv,p,win,code,small,signs,?_,?_⟩
  · intro i c hi hc
    have t : (bit u i ↔ positive ps b.pos i z) ∧ (¬ bit u i ↔ negative ps b.neg i z) :=
      read i hi
    rwa [positiveAt b.pos hc,negativeAt b.neg hc] at t
  · intro i c hi hc
    have t := signs.installed i hi
    rw [requestAt neg hc] at t
    exact t.trans (b.negAt code c
      (lt_of_lt_of_le (hc.low full (ext k ρ) (.var 0) hi) depth)).symm

#print axioms signedBook
#print axioms requestBook
#print axioms pay
end LTF.TOP2.Branch.Raw
