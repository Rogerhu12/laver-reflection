import LTF.TOP3.Host

/-! T3-R. The original height sequent as a comparison on individual
rows in an accepted host. This keeps the one trial at Time.count.
Strictly smaller refers to numerical code, not position on the tape. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.H6
open I.Instruction (logical zf scheme mp gen starts inference)
variable {M : Type} [Ops M] [IsPA M]

def FixedHigh :=
  Proof (Route.Observed :: Pieces.qualified)
    (Pieces.atHeight.inst I.Lines.Reading.height)

def Minor (o : M) :=
  (∃ i a, lt i (num 7) ∧ o = pair i a) ∨ ∃ z, o = one 7 z

/-- The shorter counterexample has an actual occurrence and is checked
at its own head, after clipping to exactly one row. -/
def Smaller (d t : M) :=
  ∃ i c o v, Drops d i (row c (one 0 o) v) ∧ Minor o ∧
    lt (row c (one 0 o) (num 0)) t ∧
    Checked (row c (one 0 o) (num 0)) c ∧ ¬ Pieces.Good c

private theorem clip (c o p : M) : Cut (row c (one 0 o) p)
    (row c (one 0 o) (num 0)) := by
  let z := lineEntry c (one 0 o)
  change Cut (pair z p) (pair z (num 0))
  refine ⟨shift z (num 1),p,⟨S z,by rw [shift,mul_one],?_⟩,?_⟩
  · rw [pair,mul_zero,← numeral 0,mul_one,shift,mul_one]
    exact pow_lt_pow_two (lt_succ_self z)
  · rw [pushJoin,joinTape,one_mul,zero_add]

private theorem smallHead (ρ : Fin 6 → M) (t : M)
    (h : sat (ext t ρ) (logical (.var 0)) ∨ sat (ext t ρ) (zf (.var 0))) :
    ∃ q o p, t = row q (one 0 o) p ∧ Minor o := by
  rcases h with h|h
  · simp only [logical,starts,sat_ex,sat_and,sat] at h
    obtain ⟨i,a,hi,q,p,e⟩ := h
    exact ⟨q,pair i a,p,e,.inl ⟨i,a,hi,rfl⟩⟩
  · simp only [zf,starts,sat_ex,sat] at h
    obtain ⟨z,q,p,e⟩ := h
    exact ⟨q,one 7 z,p,e,.inr ⟨z,rfl⟩⟩

private theorem blockedStep (hi : FixedHigh) (ρ : Fin 6 → M) (bound : M)
    (no : ¬ Smaller (ρ 3) bound)
    (t : M) (small : lt t bound) (ctx : SatCtx (ext t ρ) Pieces.ctx) :
    SoundStep ρ t := by
  apply (satSegment ..).mpr
  intro seg c chk
  by_cases minor : sat (ext t ρ) (logical (.var 0)) ∨ sat (ext t ρ) (zf (.var 0))
  · obtain ⟨q,o,p,e,tag⟩ := smallHead ρ t minor
    obtain ⟨qc,ok⟩ := Leaf.shorten chk e
    subst q
    have drop : Drops t (num 0) (row c (one 0 o) p) := drops_zero.mpr e.symm
    obtain ⟨j,_,v,_,_,found,_⟩ := seg.wire drop
    have lim : le (row c (one 0 o) (num 0)) t := by
      obtain ⟨w,u,_,join⟩ := clip c o p
      rw [e,join]
      exact le_add_right _ _
    apply (Pieces.read ρ c).mpr
    exact Classical.byContradiction fun bad =>
      no ⟨add j (num 0),c,o,v,found,tag,lt_of_le_of_lt lim small,ok,bad⟩
  have line : Proof Pieces.selected (Pieces.atHeight.inst I.Lines.Reading.height) :=
    (Proof.intro ((Proof.intro hi).mp Pieces.observed)).mp Pieces.law
  have h := B.HeadCheck.realize (ext t ρ)
    (checkedHead (ext t (ext c Fin.elim0)) (.var 0) (.var 1) chk) rfl
  change (¬ sat (ext t ρ) (logical (.var 0))) → (¬ sat (ext t ρ) (zf (.var 0))) →
    (¬ sat (ext t ρ) (scheme (.var 0))) → (¬ sat (ext t ρ) (mp (.var 0))) →
    sat (ext t ρ) (gen (.var 0)) at h
  have done : SoundStep ρ t := by
    by_cases s : sat (ext t ρ) (scheme (.var 0))
    · exact soundCtx (Pieces.instanceLine line) _ ctx s
    by_cases d : sat (ext t ρ) (mp (.var 0))
    · exact soundCtx Pieces.modus _ ctx d
    exact soundCtx Pieces.generalize _ ctx
      (h (fun z => minor (.inl z)) (fun z => minor (.inr z)) s d)
  exact (satSegment ..).mp done seg c chk

/-- This comparison is unconditional. In particular an occurrence at
m = 0 is tested by the same implication, without a predecessor case. -/
theorem high_iff_smaller :
    FixedHigh ↔ ∀ (N : Type) [Ops N] [IsPA N] (τ : Fin 3 → N), Host τ →
      ∀ m c i v, Checked (single m c) c → Drops (τ 0) i (row c (one 0 (one 8 m)) v) →
      Smaller (τ 0) (single m c) := by
  constructor
  · intro hi N _ _ τ host m c i v chk dropped
    obtain ⟨j,u,z,loc⟩ := (host_iff _).mp host
    let ρ := ext z (ext u (ext j τ))
    apply Classical.byContradiction
    intro no
    have ctx := runPrior ρ (single m c) loc (blockedStep hi ρ (single m c) no)
    exact high_iff_noWire.mp hi N ρ m c ctx chk ⟨i,v,dropped⟩
  · intro force
    apply high_iff_noWire.mpr
    rintro N _ _ ρ m c ctx chk ⟨i,v,drop⟩
    obtain ⟨τ,key,host⟩ := hostOfCtx ρ _ ctx
    have hit := force N τ host m c i v chk
    rw [key] at hit
    obtain ⟨j,q,o,w,actual,_,less,ok,bad⟩ := hit drop
    have seg := (Segment.suffix actual).cut (clip q o w)
    exact bad (Pieces.prior ctx less seg ok)

def CleanHosts :=
  ∀ (N : Type) [Ops N] [IsPA N] (τ : Fin 3 → N), Host τ →
    ∀ m c i v, Checked (single m c) c →
      ¬ Drops (τ 0) i (row c (one 0 (one 8 m)) v)

/-- With the two ordinary line origins, a bad singleton anywhere in
a covered host is impossible. No condition is imposed on smaller
segments in CleanHosts. -/
theorem high_iff_clean (logic : Pieces.Origin (logical (.var 0)))
    (zfLine : Pieces.Origin (zf (.var 0))) :
    FixedHigh ↔ CleanHosts := by
  constructor
  · intro hi N _ _ τ host m c i v chk drop
    obtain ⟨j,u,z,loc⟩ := (host_iff _).mp host
    let ρ := ext z (ext u (ext j τ))
    have line : Proof Pieces.selected (Pieces.atHeight.inst I.Lines.Reading.height) :=
      (Proof.intro ((Proof.intro hi).mp Pieces.observed)).mp Pieces.law
    have all := Pieces.dispatch logic zfLine (Pieces.instanceLine line)
    have ctx := runPrior ρ (single m c) loc (fun _ _ h => soundCtx all _ h)
    exact high_iff_noWire.mp hi N ρ m c ctx chk ⟨i,v,drop⟩
  · intro clean
    apply high_iff_smaller.mpr
    intro N _ _ τ host m c i v chk drop
    exact (clean N τ host m c i v chk drop).elim

open LTF.B.Raw.ZACode (fixed sepA replA)

theorem clean_iff
    (inst : Pieces.Origin (Pieces.Logic.tag 3))
    (dist : Pieces.Origin (Pieces.Logic.tag 4))
    (subst : Pieces.Origin (Pieces.Logic.tag 6))
    (unions : Pieces.ZF.Case (fixed .union)) (powers : Pieces.ZF.Case (fixed .power))
    (sep : Pieces.ZF.Case (B.Raw.ZACode.scheme 7 sepA))
    (repl : Pieces.ZF.Case (B.Raw.ZACode.scheme 8 replA)) :
    FixedHigh ↔ CleanHosts :=
  high_iff_clean (Pieces.Logic.line inst dist subst) (Pieces.ZF.line unions powers sep repl)

#print axioms high_iff_smaller
#print axioms high_iff_clean
#print axioms clean_iff
end LTF.TOP3.High
