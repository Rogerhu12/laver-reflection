import LTF.DESCENT.Special

/-! A remaining row cannot be the output of the host, even if its
own checked segment is only a cut of the host. Its position on the
actual proof tape is strictly positive. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.B.Internal (nodeT pairT)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
open LTF.H6.Pieces.ZF (Case)
open LTF.I.References (Checked)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {t o q v : M}

inductive Kind : B.Raw.A → Prop where
  | unions : Kind (fixed .union)
  | powers : Kind (fixed .power)
  | sep : Kind (scheme 7 sepA)
  | repl : Kind (scheme 8 replA)

variable {b : B.Raw.A}

theorem Kind.universal (k : Kind b) (h : Runs b (pair o q) (num 1)) :
    Scan.universal q := by
  cases k with
  | unions => exact Scan.literalHead .union rfl h
  | powers => exact Scan.literalHead .power rfl h
  | sep => exact Scan.sepHead h
  | repl => exact Scan.replHead h

theorem notFirst (k : Kind b) (ctx : SatCtx (ext t ρ) Pieces.ctx)
    (test : Runs b (pair o q) (num 1)) : ρ 3 ≠ record o q v := by
  intro root
  obtain ⟨c,hc,shape⟩ := Translate.localOutput ρ t ctx
  have eq : q = c := (TOP3.Leaf.shorten (o := one 7 o) hc root).1
  rw [← eq] at shape
  exact shape.notAll (k.universal test)

def inside (ρ : Fin 6 → M) (o q : M) :=
  ∃ j v, Drops (ρ 3) (S j) (record o q v) ∧ lt (record o q v) (ρ 3)

theorem interior (k : Kind b) (ctx : SatCtx (ext t ρ) Pieces.ctx)
    (s : occurs ρ o q) (test : Runs b (pair o q) (num 1)) :
    inside ρ o q := by
  obtain ⟨i,w,h⟩ := s
  rcases zero_or_succ i with e|⟨j,rfl⟩
  · rw [e] at h
    exact (notFirst k ctx test (drops_zero.mp h).symm).elim
  obtain ⟨_,_,_,ltw,_⟩ := drops_pair.mp h
  exact ⟨j,w,h,ltw⟩

def internalRow : Form 9 :=
  let row : Term 11 := pairT (nodeT 0 [.var 3,nodeT 0 [nodeT 7 [.var 2]]]) (.var 0)
  .ex (.ex (.and (A.Outer.suffix (.var 8) (Laver.Arith.next (.var 1)) row)
    (.lt row (.var 8))))

theorem insideAt (σ : Fin 9 → M) : sat σ internalRow ↔
    inside (fun i : Fin 6 => σ i.succ.succ.succ) (σ 0) (σ 1) := by
  simp only [internalRow,sat_ex,sat_and,sat_suffix,sat]
  rfl

theorem interiorPA (k : Kind b) : Proof (scope b) internalRow := by
  apply I.consequence
  intro N _ _ σ g
  let τ : Fin 6 → N := fun i => σ i.succ.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) (ext (σ 2) τ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) l <;> rfl
  apply (insideAt σ).mpr
  rw [split] at g
  obtain ⟨⟨p,e⟩,hx,test⟩ := (scopeAt b τ (σ 2) (σ 1) (σ 0)).mp g
  rw [e] at hx
  exact interior k hx.1 (onTape hx.2.1) test

def lastCase (b : B.Raw.A) :=
  Proof (internalRow :: terminal :: scope b) (F.Internal.skip truth).lift

theorem reduce (k : Kind b) : Case b ↔ lastCase b := by
  constructor
  · intro h
    exact (h.more terminal).more internalRow
  · intro h
    unfold Case
    apply I.consequence
    intro N _ _ σ g
    by_cases he : sat σ terminal
    · exact soundCtx h σ ((SatCtx.cons g he).cons (soundCtx (interiorPA k) σ g))
    · exact soundCtx (withTailPA b) σ (SatCtx.cons g he)

end LTF.DESCENT
