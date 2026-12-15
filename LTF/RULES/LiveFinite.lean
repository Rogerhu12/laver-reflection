import LTF.RULES.LiveExtract

/-! Internally finite collections of the original Free signs.
One persistent support carries every requested consequence and retains
all old marks. For leaf requests the support also contains the actual
requested marks. The request codes and formulas need not be standard. -/
namespace LTF.RULES.Stable.Finite
open Laver.Arith LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem liveDef (w : Form 4) {h p s : (Fin n → M) → M}
    (dh : DT h) (dp : DT p) (ds : DT s) :
    DP (fun ρ => Live (names (h ρ)) (chart w) (p ρ) (s ρ)) := by
  let σ : (Fin n → M) → Fin 3 → M :=
    fun ρ => ext (h ρ) (ext (p ρ) (ext (s ρ) Fin.elim0))
  have spec : (fun ρ => Live (names (h ρ)) (chart w) (p ρ) (s ρ)) =
      (fun ρ => sat (σ ρ) (liveF w (.var 0) (.var 1) (.var 2))) :=
    funext fun ρ => propext (satLive (σ ρ) w (.var 0) (.var 1) (.var 2)).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dh
  | ⟨1,_⟩ => exact dp
  | ⟨2,_⟩ => exact ds

theorem forcesDef (yes : Bool) {p s c e : (Fin n → M) → M}
    (dp : DT p) (ds : DT s) (dc : DT c) (de : DT e) :
    DP (fun ρ => Free.Forces (p ρ) (s ρ) (c ρ) (e ρ) (yes = true)) := by
  let σ : (Fin n → M) → Fin 4 → M :=
    fun ρ => ext (p ρ) (ext (s ρ) (ext (c ρ) (ext (e ρ) Fin.elim0)))
  have spec :
      (fun ρ => Free.Forces (p ρ) (s ρ) (c ρ) (e ρ) (yes = true)) =
      (fun ρ => sat (σ ρ) (Free.forcesF (.var 0) (.var 1) (.var 2) (.var 3) yes)) :=
    funext fun ρ => propext
      (Free.sat_forces (σ ρ) (.var 0) (.var 1) (.var 2) (.var 3) yes).symm
  rw [spec]
  apply Cutoff.dp_sat
  intro j
  match j with
  | ⟨0,_⟩ => exact dp
  | ⟨1,_⟩ => exact ds
  | ⟨2,_⟩ => exact dc
  | ⟨3,_⟩ => exact de

variable {w : Form 4} {h p s : M}

/-- The internal induction collects fixed supports, not a family of
unrelated masks selected separately at each challenge. -/
theorem collect (yes : Bool) (request : M)
    (source : ∀ c e, mark request c e →
      ∃ p s, Live (names h) (chart w) p s ∧
        Free.Forces p s c e (yes = true)) :
    ∃ p s, Live (names h) (chart w) p s ∧
      ∀ c e, mark request c e → Free.Forces p s c e (yes = true) := by
  let R := fun k => ∃ p s, Live (names h) (chart w) p s ∧
    ∀ c e, lt (pair c e) k → mark request c e →
      Free.Forces p s c e (yes = true)
  have dp : Definable R := by
    unfold Definable R
    apply dp_ex
    apply dp_ex
    apply dp_and
    · exact liveDef w (dt_const h) (dt_var 1) (dt_var 0)
    · apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 4)
      · apply dp_imp
        · exact dp_mark (dt_const request) (dt_var 1) (dt_var 0)
        · exact forcesDef yes (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0)
  have built : R request := by
    apply induction_on request dp
    · exact ⟨num 0,num 0,Live.empty,fun _ _ low _ =>
        (not_lt_zero _ low).elim⟩
    · intro k ih
      obtain ⟨p,s,live,previous⟩ := ih
      by_cases needed : ∃ c e, k = pair c e ∧ mark request c e
      · obtain ⟨c,e,code,hit⟩ := needed
        obtain ⟨u,v,new,forced⟩ := source c e hit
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

theorem collectPositive (request : M)
    (source : ∀ c e, mark request c e →
      Free.Positive (names h) (chart w) c e) :
    ∃ p s, Live (names h) (chart w) p s ∧
      ∀ c e, mark request c e → Free.Forces p s c e True := by
  have supplied : ∀ c e, mark request c e →
      ∃ p s, Live (names h) (chart w) p s ∧
        Free.Forces p s c e (true = true) := by
    intro c e hit
    simpa only [eq_self] using (Stable.positiveIff.mp (source c e hit))
  simpa only [eq_self] using (collect true request supplied)

theorem collectNegative (request : M)
    (source : ∀ c e, mark request c e →
      Free.Negative (names h) (chart w) c e) :
    ∃ p s, Live (names h) (chart w) p s ∧
      ∀ c e, mark request c e → Free.Forces p s c e False := by
  have supplied : ∀ c e, mark request c e →
      ∃ p s, Live (names h) (chart w) p s ∧
        Free.Forces p s c e (false = true) := by
    intro c e hit
    simpa only [Bool.false_eq_true] using (Stable.negativeIff.mp (source c e hit))
  simpa only [Bool.false_eq_true] using (collect false request supplied)

theorem collectSigned (live : Live (names h) (chart w) p s)
    (yes no : M)
    (positive : ∀ c e, mark yes c e → Free.Positive (names h) (chart w) c e)
    (negative : ∀ c e, mark no c e → Free.Negative (names h) (chart w) c e) :
    ∃ r t, Live (names h) (chart w) r t ∧ Free.Includes p s r t ∧
      (∀ c e, mark yes c e → Free.Forces r t c e True) ∧
      (∀ c e, mark no c e → Free.Forces r t c e False) := by
  obtain ⟨a,b,posLive,posForce⟩ := collectPositive yes positive
  obtain ⟨c,d,negLive,negForce⟩ := collectNegative no negative
  obtain ⟨u,v,both,left,right⟩ := posLive.merge negLive
  obtain ⟨r,t,all,original,extra⟩ := live.merge both
  exact ⟨r,t,all,original,
    fun c e hit => ((posForce c e hit).mono left).mono extra,
    fun c e hit => ((negForce c e hit).mono right).mono extra⟩

theorem forcePos {D : M → Prop} {W : Choice.Choices M} {c e : M}
    (live : Live D W p s) (leaf : Free.Leaf c)
    (forced : Free.Forces p s c e True) : mark p c e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,table⟩ := live.complete c e
  have legal : Free.Legal p s c e t False :=
    Free.leafLegal leaf no (fun _ => id)
  obtain ⟨u,full,_,top⟩ := Free.advance table legal
  exact top.mp ((forced u full).mpr trivial)

theorem forceNeg {D : M → Prop} {W : Choice.Choices M} {c e : M}
    (live : Live D W p s) (leaf : Free.Leaf c)
    (forced : Free.Forces p s c e False) : mark s c e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,table⟩ := live.complete c e
  have legal : Free.Legal p s c e t True :=
    Free.leafLegal leaf (fun _ => trivial) (fun hit => (no hit).elim)
  obtain ⟨u,full,_,top⟩ := Free.advance table legal
  exact (forced u full).mp (top.mpr trivial)

/-- Leaf requests are present as literal marks in the common support. -/
theorem collectLeaves (live : Live (names h) (chart w) p s)
    (yes no : M)
    (leaf : ∀ c e, mark yes c e ∨ mark no c e → Free.Leaf c)
    (positive : ∀ c e, mark yes c e → Free.Positive (names h) (chart w) c e)
    (negative : ∀ c e, mark no c e → Free.Negative (names h) (chart w) c e) :
    ∃ r t, Live (names h) (chart w) r t ∧
      Free.Includes p s r t ∧ Free.Includes yes no r t := by
  obtain ⟨r,t,all,keep,posForce,negForce⟩ := collectSigned live yes no positive negative
  exact ⟨r,t,all,keep,
    ⟨fun c e hit => forcePos all (leaf c e (.inl hit)) (posForce c e hit),
      fun c e hit => forceNeg all (leaf c e (.inr hit)) (negForce c e hit)⟩⟩

/-- In particular, a finite leaf request with global signs is itself
a persistent seed. No assertion is made that it is already a Mask. -/
theorem marked (yes no : M)
    (leaf : ∀ c e, mark yes c e ∨ mark no c e → Free.Leaf c)
    (positive : ∀ c e, mark yes c e → Free.Positive (names h) (chart w) c e)
    (negative : ∀ c e, mark no c e → Free.Negative (names h) (chart w) c e) :
    Live (names h) (chart w) yes no := by
  obtain ⟨r,t,all,_,requested⟩ :=
    collectLeaves (h := h) (w := w) Live.empty yes no leaf positive negative
  exact all.mono requested

theorem joint (live : Live (names h) (chart w) p s)
    (yes no : M)
    (positive : ∀ c e, mark yes c e → Free.Positive (names h) (chart w) c e)
    (negative : ∀ c e, mark no c e → Free.Negative (names h) (chart w) c e) :
    ∃ r t, Live (names h) (chart w) r t ∧ Free.Includes p s r t ∧
      ∀ e cut, ∃ z, Free.Compatible r t cut e z ∧
        (∀ c, lt c cut → mark yes c e → bit z c) ∧
        (∀ c, lt c cut → mark no c e → ¬ bit z c) := by
  obtain ⟨r,t,all,keep,posForce,negForce⟩ := collectSigned live yes no positive negative
  refine ⟨r,t,all,keep,?_⟩
  intro e cut
  obtain ⟨z,table⟩ := all.complete cut e
  exact ⟨z,table,
    fun c small hit => (posForce c e hit z (table.atCode small)).mpr trivial,
    fun c small hit bit => (negForce c e hit z (table.atCode small)).mp bit⟩

#print axioms collect
#print axioms collectSigned
#print axioms collectLeaves
#print axioms marked
#print axioms joint
end LTF.RULES.Stable.Finite
