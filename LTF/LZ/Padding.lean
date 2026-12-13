import LTF.LZ.Terminal

/-! Examples with a ZF source at the end of an accepted tape. The
parameterized acceptance argument follows LA2.Pad, with the actual ZF
certificate carried in both the final code and the length witness. -/
namespace LTF.LZ.Terminal
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal

set_option maxRecDepth 4096

def longer (z : B.ZAx) (p : B.Tape) := B.tapeCode (p ++ singleton z)

theorem preserve (z : B.ZAx) {p : B.Tape} {c : B.Fm}
    (h : B.check (.te B.embedding) p c = true) :
    B.Prf_TE (longer z p) c.code = true := by
  have step : B.check (.te B.embedding) (singleton z) z.form = true :=
    B.single_correct (o := .zf z) rfl
  exact B.Prf_iff.mpr ⟨p ++ singleton z,c,rfl,rfl,B.check_append h (B.check_iff.mp step).1⟩

theorem terminalIndex {M : Type} [Ops M] [IsPA M] (z : B.ZAx) (p : B.Tape) :
    ∃ j : M, Drops (num (longer z p)) j (num (tape z)) := by
  induction p with
  | nil => exact ⟨_,drops_start _⟩
  | cons a p ih =>
    obtain ⟨i,hi⟩ := ih
    have e : (num (longer z (a :: p)) : M) = pair (num a.code) (num (longer z p)) :=
      B.HeadCheck.numCons a.code (longer z p)
    rw [e]
    exact ⟨_,drops_next _ hi⟩


def inputFor (D : Triple) (k : A.Outer.Backend) (z : B.ZAx) (p : B.Tape) (c : B.Fm) : Form 3 :=
  .and (.eq (.var 0) (.num (longer z p))) (.and D.shape
    (.ex (.and (A.Outer.instanceGraph (.var 3) (.var 2) (.var 0))
      (A.Outer.bin k.translate (.var 0) (.num c.code)))))

def input := inputFor I.datum I.fixedBackend

private theorem acceptWith (D : Triple) (k : A.Outer.Backend)
    (hd : D.checked = A.Outer.checked k (.var 2) (.var 1) (.var 0))
    (z : B.ZAx) (p : B.Tape) (c : B.Fm)
    (pass : ∀ (M : Type) [Ops M] [IsPA M],
      sat (ext (num (longer z p) : M) (ext (num c.code) Fin.elim0)) k.prfTE) :
    Proof [] (.imp (inputFor D k z p c) D.accepted) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,inputFor,sat_and,sat,sat_and,sat_ex,Triple.accepted,sat_and,hd]
  rintro ⟨eq,shape,u,hu⟩
  refine ⟨shape,?_⟩
  simp only [A.Outer.checked,A.Outer.instanceGraph,sat_ex,sat_and,I.Lines.ternary,
    I.Lines.binary,val_lift,val] at hu ⊢
  refine ⟨u,num c.code,hu.1,hu.2,?_⟩
  change ρ 0 = num (longer z p) at eq
  rw [eq]
  exact pass N

theorem accept (z : B.ZAx) {p : B.Tape} {c : B.Fm}
    (ok : B.check (.te B.embedding) p c = true) :
    Proof [] (.imp (input z p c) I.datum.accepted) := by
  apply acceptWith I.datum I.fixedBackend rfl z p c
  intro N o a
  have chk : Proof ([] : Context 0) (B.prfAt (.num (longer z p)) (.num c.code)) :=
    B.prf_num (preserve z ok)
  exact (I.Lines.prf (M := N) Fin.elim0 _ _).mp (sound chk Fin.elim0)

#print axioms accept
end LTF.LZ.Terminal
