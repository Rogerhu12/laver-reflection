import LTF.DESCENT.Frame
import LTF.I.ReferenceScan

/-! Test an actual occurrence by cutting the record immediately after
its head. The host tape, its proof of acceptance, the guessed valuation
and the trial are never replaced. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B.HeadCheck LTF.I.References
open LTF.B (ZAx)
open LTF.B.Raw.ZACode (fixed fixed_iff scheme sepA replA sep_iff repl_iff)
open LTF.H6.Pieces.ZF (Case)
variable {M : Type} [Ops M] [IsPA M] {z c t p : M} {ρ : Fin 6 → M}

def cell (z c : M) := record z c (num 0)
def occurs (ρ : Fin 6 → M) (z c : M) := ∃ i p, Drops (ρ 3) i (record z c p)

theorem cutHead (z c p : M) : Cut (record z c p) (cell z c) := by
  suffices cut : ∀ v : M, Cut (pair v p) (pair v (num 0)) from cut _
  intro v
  refine ⟨shift v (num 1),p,⟨S v,by rw [shift,mul_one],?_⟩,?_⟩
  · rw [pair,mul_zero,← numeral 0,mul_one,shift,mul_one]
    exact pow_lt_pow_two (lt_succ_self v)
  · rw [pushJoin,joinTape,one_mul,zero_add]

theorem trim (z c : M) (pos : p ≠ num 0) : lt (cell z c) (record z c p) := by
  have nz := (zero_le p).resolve_right (Ne.symm pos)
  exact mul_lt_mul_of_pos_left (succ_lt_succ (mul_lt_mul_of_pos_left nz zero_lt_two))
    (two_pow_pos _)

theorem onTape (seg : Segment (ρ 3) (record z c p)) : occurs ρ z c := by
  obtain ⟨k,_,v,_,_,h,_⟩ := seg.wire (drops_start (record z c p))
  exact ⟨add k (num 0),v,h⟩

theorem asSegment (s : occurs ρ z c) : Segment (ρ 3) (cell z c) := by
  obtain ⟨i,p,hd⟩ := s
  exact (Segment.suffix hd).cut (cutHead z c p)

theorem priorCell (ctx : SatCtx (ext t ρ) Pieces.ctx)
    (s : occurs ρ z c) (chk : Checked (cell z c) c) (ltc : lt (cell z c) t) :
    Pieces.Good c := Pieces.prior ctx ltc (asSegment s) chk

/-- Even for a nonstandard certificate, if the singleton passes and
the original row has a nonempty tail, the *actual* sequent follows. -/
theorem nonempty (hx : present ρ (record z c p) c) (chk : Checked (cell z c) c)
    (nz : p ≠ num 0) : Pieces.Good c :=
  priorCell hx.1 (onTape hx.2.1) chk (trim z c nz)

/-- Every external ZF instance passes the internal single-record test in
every model of PA. This is a proof for symbolic z, not a computation of
the (very large) numeral of a particular proof. -/
theorem checkCell (a : ZAx) :
    Checked (cell (num a.code : M) (num a.form.code)) (num a.form.code) := by
  let u := B.single (.zf a) a.form
  have ok : B.check B.TE u a.form = true := B.single_correct (o := .zf a) rfl
  have raw := sound (B.Raw.scan_num ((B.Prf_code B.TE u a.form).trans ok))
    (M := M) Fin.elim0
  rw [satGraph,valPair] at raw
  have h : Checked (num (B.tapeCode u) : M) (num a.form.code) := directChecked raw
  simp only [u,B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons] at h
  exact h

def alone (a : ZAx) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx (ext (cell (num a.code) (num a.form.code)) ρ) Pieces.ctx →
    occurs ρ (num a.code) (num a.form.code) → Pieces.Good (num a.form.code : N)

theorem atInstance {a : ZAx} {b : B.Raw.A}
    (pass : b.run (B.cons a.code a.form.code) = 1) (h : Case b) : alone a := by
  intro N _ _ σ ctx occ
  let z : N := num a.code
  let c : N := num a.form.code
  have test := instanceRun (z := a) pass (ext z (ext c (ext (cell z c) σ))) rfl rfl
  rw [L1.ZFStep.test,satGraph,valPair] at test
  exact (caseIff b).mp h N σ z c (num 0) ⟨ctx,asSegment occ,checkCell a⟩ test

theorem fixedIff (a : ZAx) : Case (fixed a) ↔ alone a := by
  refine ⟨atInstance ((fixed_iff a _ _).mpr ⟨rfl,rfl⟩),fun h => (caseIff _).mpr ?_⟩
  intro N _ _ σ z c v hx pass
  obtain ⟨_,u,d⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons a.code a.form.code)) pass
  have eq := (runId u).symm.trans (runLit d)
  rw [numCons] at eq
  obtain ⟨rfl,rfl⟩ := pair_inj eq
  by_cases e : v = num 0
  · subst v
    exact h N σ hx.1 (onTape hx.2.1)
  exact nonempty hx (checkCell a) e

def avoids (a : ZAx) : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N),
    SatCtx (ext (cell (num a.code) (num a.form.code)) ρ) Pieces.ctx →
    ¬ occurs ρ (num a.code) (num a.form.code)

theorem aloneIff {a : ZAx} (bad : ∀ (N : Type) [Ops N] [IsPA N], Refuted N a) :
    alone a ↔ avoids a :=
  ⟨fun h N _ _ σ ctx occ => bad N (h N σ ctx occ),
   fun h N _ _ σ ctx occ => (h N σ ctx occ).elim⟩

theorem unionIff : Case (fixed .union) ↔ avoids .union :=
  (fixedIff _).trans (aloneIff noUnion)

theorem powerIff : Case (fixed .power) ↔ avoids .power :=
  (fixedIff _).trans (aloneIff noPower)

theorem separationNecessary (h : Case (scheme 7 sepA)) :
    avoids (.sep inhabitedMatrix) :=
  (aloneIff noSeparation).mp (atInstance
    ((sep_iff _ _).mpr ⟨inhabitedMatrix,rfl,rfl⟩) h)

theorem replacementNecessary (h : Case (scheme 8 replA)) :
    avoids (.repl nextMatrix) :=
  (aloneIff noReplacement).mp (atInstance
    ((repl_iff _ _).mpr ⟨nextMatrix,rfl,rfl⟩) h)

end LTF.DESCENT
