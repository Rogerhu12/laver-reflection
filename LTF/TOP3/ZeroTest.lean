import LTF.TOP3.Minimum

/-! T3-R. A test on one specific enlarged host. At the least scheme
code the selected context can be decided from the original tape alone,
once its extended test and negative arithmetic input are fixed. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.H6 LTF.TOP3.Retape
variable {M : Type} [Ops M] [IsPA M] {b a q d w : M}

private theorem clipAgain (c o p : M) : Cut (row c (one 0 o) p)
    (row c (one 0 o) (num 0)) := by
  let z := lineEntry c (one 0 o)
  change Cut (pair z p) (pair z (num 0))
  refine ⟨shift z (num 1),p,⟨S z,by rw [shift,mul_one],?_⟩,?_⟩
  · rw [pair,mul_zero,← numeral 0,mul_one,shift,mul_one]
    exact pow_lt_pow_two (lt_succ_self z)
  · rw [pushJoin,joinTape,one_mul,zero_add]

private theorem priorOrigin {ρ : Fin 6 → M} {c o v u : M}
    (no : ¬ Smaller (ρ 3) (zrow M)) (tag : Minor o)
    (small : lt (row u (one 0 o) v) (zrow M))
    (seg : Segment (ρ 3) (row u (one 0 o) v)) (chk : Checked (row u (one 0 o) v) c) :
    sat (ext c ρ) truth := by
  obtain ⟨eq,ok⟩ := Leaf.shorten chk rfl
  subst u
  obtain ⟨j,_,p,_,_,actual,_⟩ := seg.wire (drops_start _)
  have lim : le (row c (one 0 o) (num 0)) (row c (one 0 o) v) := by
    obtain ⟨z,t,_,e⟩ := clipAgain c o v
    rw [e]
    exact le_add_right _ _
  apply (Pieces.read ρ c).mpr
  exact Classical.byContradiction fun bad =>
    no ⟨_,c,o,p,actual,tag,lt_of_le_of_lt lim small,ok,bad⟩

private theorem zeroStep (ρ : Fin 6 → M) (no : ¬ Smaller (ρ 3) (zrow M))
    (t : M) (small : lt t (zrow M)) (ctx : SatCtx (ext t ρ) Pieces.ctx) :
    SoundStep ρ t := by
  apply (satSegment ..).mpr
  intro seg c chk
  have h : Head t := checkedHead (ext t (ext c Fin.elim0)) (.var 0) (.var 1) chk
  cases h with
  | logic u p i a k => exact priorOrigin no (.inl ⟨i,a,k,rfl⟩) small seg chk
  | zf u p z => exact priorOrigin no (.inr ⟨z,rfl⟩) small seg chk
  | scheme u p m =>
    obtain ⟨eq,ok⟩ := Leaf.shorten chk rfl
    subst u
    have lim := zeroLeast (m := m) ok
    obtain ⟨v,x,_,e⟩ := clipAgain c (one 8 m) p
    rw [e] at small
    exact (not_lt_of_le (le_trans lim (le_add_right _ _)) small).elim
  | mp u p i j a =>
    let t := row u (three 1 i j a) p
    have tag : sat (ext t ρ) (I.Instruction.mp (.var 0)) := by
      simp only [I.Instruction.mp,I.Instruction.inference,I.Instruction.starts,sat_ex,sat]
      exact ⟨i,j,a,u,p,rfl⟩
    exact (satSegment ..).mp (soundCtx Pieces.modus _ ctx tag) seg c chk
  | gen u p i j a =>
    let t := row u (three 2 i j a) p
    have tag : sat (ext t ρ) (I.Instruction.gen (.var 0)) := by
      simp only [I.Instruction.gen,I.Instruction.inference,I.Instruction.starts,sat_ex,sat]
      exact ⟨i,j,a,u,p,rfl⟩
    exact (satSegment ..).mp (soundCtx Pieces.generalize _ ctx tag) seg c chk

/-- Precisely the two priors for this environment. No soundness
hypothesis for logic, ZF or a smaller instance is assumed. -/
theorem zeroContext (ρ : Fin 6 → M) (loc : SatCtx ρ (Time.localCtx r.plan)) :
    SatCtx (ext (zrow M) ρ) Pieces.ctx ↔ ¬ Smaller (ρ 3) (zrow M) := by
  constructor
  · rintro ctx ⟨i,c,o,v,actual,_,less,ok,bad⟩
    exact bad (Pieces.prior ctx less ((Segment.suffix actual).cut (clipAgain c o v)) ok)
  · exact fun no => runPrior ρ (zrow M) loc (zeroStep ρ no)

def selectedZero (τ : Fin 3 → M) :=
  ∃ i u z, SatCtx (ext (num 0) (ext (zrow M) (ext z (ext u (ext i τ))))) Pieces.selected

private theorem onceMore {d w : M} (width : Tight d w)
    (old : Smaller d (zrow M)) : Smaller (extendTape d w) (zrow M) := by
  obtain ⟨i,c,o,v,actual,rest⟩ := old
  have cut : Cut (extendTape d w) d := ⟨w,zrow M,width.1,rfl⟩
  obtain ⟨y,h,pre⟩ := cut.follow actual
  obtain ⟨p,rfl,_⟩ := pre.peel
  exact ⟨i,c,o,p,h,rest⟩

theorem zeroQuery (src : Source b a q) (h : Direct d q) (width : Tight d w)
    (bad : ¬ sat (args b a d) I.datum.truth) :
    selectedZero (args b a (extendTape d w)) ↔
      Test (args b a (extendTape d w)) ∧ ¬ Smaller d (zrow M) := by
  let τ := args b a (extendTape d w)
  constructor
  · rintro ⟨i,u,z,sel⟩
    let ρ := ext z (ext u (ext i τ))
    have ctx := ((selected_iff ρ _ _).mp sel).1
    have loc : SatCtx ρ (Time.localCtx r.plan) :=
      (raise_iff (zrow M)).mp (fun _ g => ctx _ (.tail _ (.tail _ g)))
    have host : Host τ := (host_iff τ).mpr ⟨i,u,z,loc⟩
    exact ⟨(atTrial src h width bad).mp host,
      fun old => (zeroContext ρ loc).mp ctx (onceMore width old)⟩
  · rintro ⟨test,no⟩
    have host := (atTrial src h width bad).mpr test
    obtain ⟨i,u,z,loc⟩ := (host_iff τ).mp host
    let ρ := ext z (ext u (ext i τ))
    have ctx := (zeroContext ρ loc).mpr (fun g => no (originalFailure h width g))
    obtain ⟨j,row⟩ := (withZero h width).2
    exact ⟨i,u,z,(selected_iff ρ (zrow M) (num 0)).mpr
      ⟨ctx,_,rfl,tailOk 0,j,num 0,row⟩⟩

theorem counterexampleAtZero {τ : Fin 3 → M} (hit : selectedZero τ) : ¬ FixedHigh := by
  obtain ⟨i,u,z,s⟩ := hit
  exact fun hi => soundCtx (high_iff.mp hi) _ s rfl

#print axioms zeroContext
#print axioms zeroQuery
#print axioms counterexampleAtZero
end LTF.TOP3.High
