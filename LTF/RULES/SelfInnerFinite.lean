import LTF.RULES.SelfInnerCoherence

/-! Internally finite simultaneous signed premises. All requested
consequences are collected into one persistent support, preserving
every original mark. This is a base-consistency lemma for a future
logical derivation closure, not a premise that logical axioms are
already valid in the self-only reading. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem liveDef (w : Form 4) {h p s : (Fin n → M) → M}
    (dh : DT h) (dp : DT p) (ds : DT s) :
    DP (fun ρ => Live (names (h ρ)) (chart w) (p ρ) (s ρ)) := by
  let σ : (Fin n → M) → Fin 3 → M :=
    fun ρ => ext (h ρ) (ext (p ρ) (ext (s ρ) Fin.elim0))
  have spec : (fun ρ => Live (names (h ρ)) (chart w) (p ρ) (s ρ)) =
      (fun ρ => sat (σ ρ) (liveF w (.var 0) (.var 1) (.var 2))) :=
    funext fun ρ => propext (sat_live (σ ρ) w (.var 0) (.var 1) (.var 2)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact dp
  | ⟨2,_⟩ => exact ds

theorem forcesFalseDef {p s c e : (Fin n → M) → M}
    (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => Forces (p ρ) (s ρ) (c ρ) (e ρ) False) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (p ρ) (ext (s ρ) (ext (c ρ) (ext (e ρ) Fin.elim0)))
  have spec : (fun ρ => Forces (p ρ) (s ρ) (c ρ) (e ρ) False) =
      (fun ρ => sat (σ ρ) (forcesF (.var 0) (.var 1) (.var 2) (.var 3) false)) :=
    funext fun ρ => propext
      (sat_forcesFalse (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dp
  | ⟨1,_⟩ => exact ds
  | ⟨2,_⟩ => exact dc
  | ⟨3,_⟩ => exact de

variable {h p s : M}

theorem collectPositive (request : M)
    (source : ∀ c e, mark request c e →
      Positive (names h) (chart selector) c e) :
    ∃ p s, Live (names h) (chart selector) p s ∧
      ∀ c e, mark request c e → Forces p s c e True := by
  let R := fun k => ∃ p s, Live (names h) (chart selector) p s ∧
    ∀ c e, lt (pair c e) k → mark request c e → Forces p s c e True
  have dp : Definable R := by
    unfold Definable R
    apply dp_ex
    apply dp_ex
    apply dp_and
    · exact liveDef selector (dt_const h) (dt_var 1) (dt_var 0)
    · apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 4)
      · apply dp_imp
        · exact dp_mark (dt_const request) (dt_var 1) (dt_var 0)
        · exact forcesTrueDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)
  have built : R request := by
    apply induction_on request dp
    · exact ⟨num 0,num 0,Live.empty,fun _ _ low _ =>
        (not_lt_zero _ low).elim⟩
    · intro k ih
      obtain ⟨p,s,live,previous⟩ := ih
      by_cases needed : ∃ c e, k = pair c e ∧ mark request c e
      · obtain ⟨c,e,code,hit⟩ := needed
        obtain ⟨u,v,new,forced⟩ := positiveIff.mp (source c e hit)
        obtain ⟨r,t,both,left,right⟩ := live.merge new
        refine ⟨r,t,both,?_⟩
        intro q z low asked
        rcases lt_succ.mp low with old | eq
        · exact (previous q z old asked).mono left
        · obtain ⟨rfl,rfl⟩ := pair_inj (eq.trans code)
          exact forced.mono right
      · refine ⟨p,s,live,?_⟩
        intro q z low asked
        rcases lt_succ.mp low with old | eq
        · exact previous q z old asked
        · exact (needed ⟨q,z,eq.symm,asked⟩).elim
  obtain ⟨p,s,live,forced⟩ := built
  exact ⟨p,s,live,fun c e hit => forced c e (Names.bit_lt hit) hit⟩

theorem collectNegative (request : M)
    (source : ∀ c e, mark request c e →
      Negative (names h) (chart selector) c e) :
    ∃ p s, Live (names h) (chart selector) p s ∧
      ∀ c e, mark request c e → Forces p s c e False := by
  let R := fun k => ∃ p s, Live (names h) (chart selector) p s ∧
    ∀ c e, lt (pair c e) k → mark request c e → Forces p s c e False
  have dp : Definable R := by
    unfold Definable R
    apply dp_ex
    apply dp_ex
    apply dp_and
    · exact liveDef selector (dt_const h) (dt_var 1) (dt_var 0)
    · apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 4)
      · apply dp_imp
        · exact dp_mark (dt_const request) (dt_var 1) (dt_var 0)
        · exact forcesFalseDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)
  have built : R request := by
    apply induction_on request dp
    · exact ⟨num 0,num 0,Live.empty,fun _ _ low _ =>
        (not_lt_zero _ low).elim⟩
    · intro k ih
      obtain ⟨p,s,live,previous⟩ := ih
      by_cases needed : ∃ c e, k = pair c e ∧ mark request c e
      · obtain ⟨c,e,code,hit⟩ := needed
        obtain ⟨u,v,new,forced⟩ := negativeIff.mp (source c e hit)
        obtain ⟨r,t,both,left,right⟩ := live.merge new
        refine ⟨r,t,both,?_⟩
        intro q z low asked
        rcases lt_succ.mp low with old | eq
        · exact (previous q z old asked).mono left
        · obtain ⟨rfl,rfl⟩ := pair_inj (eq.trans code)
          exact forced.mono right
      · refine ⟨p,s,live,?_⟩
        intro q z low asked
        rcases lt_succ.mp low with old | eq
        · exact previous q z old asked
        · exact (needed ⟨q,z,eq.symm,asked⟩).elim
  obtain ⟨p,s,live,forced⟩ := built
  exact ⟨p,s,live,fun c e hit => forced c e (Names.bit_lt hit) hit⟩

theorem collectSigned (live : Live (names h) (chart selector) p s)
    (yes no : M)
    (positive : ∀ c e, mark yes c e → Positive (names h) (chart selector) c e)
    (negative : ∀ c e, mark no c e → Negative (names h) (chart selector) c e) :
    ∃ r t, Live (names h) (chart selector) r t ∧ Free.Includes p s r t ∧
      (∀ c e, mark yes c e → Forces r t c e True) ∧
      (∀ c e, mark no c e → Forces r t c e False) := by
  obtain ⟨a,b,posLive,posForce⟩ := collectPositive yes positive
  obtain ⟨c,d,negLive,negForce⟩ := collectNegative no negative
  obtain ⟨u,v,both,left,right⟩ := posLive.merge negLive
  obtain ⟨r,t,all,original,extra⟩ := live.merge both
  exact ⟨r,t,all,original,
    fun c e hit => ((posForce c e hit).mono left).mono extra,
    fun c e hit => ((negForce c e hit).mono right).mono extra⟩

theorem joint (live : Live (names h) (chart selector) p s)
    (yes no : M)
    (positive : ∀ c e, mark yes c e → Positive (names h) (chart selector) c e)
    (negative : ∀ c e, mark no c e → Negative (names h) (chart selector) c e) :
    ∃ r t, Live (names h) (chart selector) r t ∧ Free.Includes p s r t ∧
      ∀ e, Assignment.Admissible (names h) e → ∀ cut,
        ∃ z, Compatible r t cut e z ∧
          (∀ c, lt c cut → mark yes c e → bit z c) ∧
          (∀ c, lt c cut → mark no c e → ¬ bit z c) := by
  obtain ⟨r,t,all,keep,posForce,negForce⟩ := collectSigned live yes no positive negative
  refine ⟨r,t,all,keep,?_⟩
  intro e admitted cut
  obtain ⟨z,table⟩ := all.complete admitted cut
  exact ⟨z,table,
    fun c small hit => (posForce c e hit z (table.atCode small)).mpr trivial,
    fun c small hit bit => (negForce c e hit z (table.atCode small)).mp bit⟩


theorem originalJoint (live : Stable.Live (names h) (chart selector) p s)
    (yes no : M)
    (positive : ∀ c e, mark yes c e → Free.Positive (names h) (chart selector) c e)
    (negative : ∀ c e, mark no c e → Free.Negative (names h) (chart selector) c e) :
    ∃ r t, Live (names h) (chart selector) r t ∧ Free.Includes p s r t ∧
      ∀ e, Assignment.Admissible (names h) e → ∀ cut,
        ∃ z, Compatible r t cut e z ∧
          (∀ c, lt c cut → mark yes c e → bit z c) ∧
          (∀ c, lt c cut → mark no c e → ¬ bit z c) :=
  joint (fromLive live) yes no
    (fun c e hit => fromPositive (positive c e hit))
    (fun c e hit => fromNegative (negative c e hit))

#print axioms originalJoint
#print axioms collectPositive
#print axioms collectNegative
#print axioms collectSigned
#print axioms joint
end LTF.RULES.SelfInner
