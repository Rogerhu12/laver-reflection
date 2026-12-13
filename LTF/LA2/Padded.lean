import LTF.LA2.Terminal

/-! Put the unused equality axiom at the oldest end of an arbitrary
checked finite tape. Keep the arithmetic input, its translation, the
trial and the grouped tests in PA. No claim about externally enumerating
all internally accepted tapes is involved. -/
namespace LTF.LA2.Pad
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal

set_option maxRecDepth 4096

def extend (p : B.Tape) := B.tapeCode (p ++ line)

theorem check {p : B.Tape} {c : B.Fm}
    (h : B.check (.te B.embedding) p c = true) :
    B.Prf_TE (extend p) c.code = true := by
  have head : B.check (.te B.embedding) line (.eq 0 0) = true :=
    B.single_correct (o := .refl 0) rfl
  exact B.Prf_iff.mpr ⟨p ++ line,c,rfl,rfl,B.check_append h (B.check_iff.mp head).1⟩

variable {M : Type} [Ops M] [IsPA M]

theorem atEnd (p : B.Tape) :
    ∃ j : M, Drops (num (extend p)) j (num tape) := by
  induction p with
  | nil => exact ⟨_,drops_start _⟩
  | cons l p ih =>
    obtain ⟨j,hj⟩ := ih
    have e : (num (extend (l :: p)) : M) = pair (num l.code) (num (extend p)) :=
      B.HeadCheck.numCons l.code (extend p)
    rw [e]
    exact ⟨_,drops_next _ hj⟩

/-- d,a,b. Retain the actual instance and translation graphs. -/
private def targetFor (D : Triple) (K : A.Outer.Backend) (p : B.Tape) (c : B.Fm) : Form 3 :=
  .and (.eq (.var 0) (.num (extend p))) (.and D.shape
    (.ex (.and (A.Outer.instanceGraph (.var 3) (.var 2) (.var 0))
      (A.Outer.bin K.translate (.var 0) (.num c.code)))))

def target := targetFor I.datum I.fixedBackend

private theorem assemble (D : Triple) (K : A.Outer.Backend)
    (hd : D.checked = A.Outer.checked K (.var 2) (.var 1) (.var 0))
    {p : B.Tape} {c : B.Fm}
    (proof : ∀ (M : Type) [Ops M] [IsPA M],
      sat (ext (num (extend p) : M) (ext (num c.code) Fin.elim0)) K.prfTE) :
    Proof [] (.imp (targetFor D K p c) D.accepted) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,targetFor,sat_and,sat,sat_and,sat_ex,Triple.accepted,sat_and,hd]
  rintro ⟨eq,shape,u,hu⟩
  refine ⟨shape,?_⟩
  simp only [A.Outer.checked,A.Outer.instanceGraph,sat_ex,sat_and,I.Lines.ternary,
    I.Lines.binary,val_lift,val] at hu ⊢
  refine ⟨u,num c.code,hu.1,hu.2,?_⟩
  change ρ 0 = num (extend p) at eq
  rw [eq]
  exact proof N

theorem accepts {p : B.Tape} {c : B.Fm} (ok : B.check (.te B.embedding) p c = true) :
    Proof [] (.imp (target p c) I.datum.accepted) := by
  apply assemble I.datum I.fixedBackend rfl (p := p) (c := c)
  intro N o a
  have cert : Proof ([] : Context 0) (B.prfAt (.num (extend p)) (.num c.code)) :=
    B.prf_num (check ok)
  exact (I.Lines.prf (M := N) Fin.elim0 _ _).mp (sound cert Fin.elim0)

omit [IsPA M] in
theorem targetTape (p : B.Tape) (c : B.Fm) (ρ : Fin 3 → M)
    (h : sat ρ (target p c)) : ρ 0 = num (extend p) :=
  ((sat_and ..).mp h).1

#print axioms accepts
end LTF.LA2.Pad
