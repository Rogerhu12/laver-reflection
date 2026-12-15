import LTF.TOPBACK.Reader
import LTF.TOPBACK.Critical
import LTF.TOP3.Construct
import LTF.DESCENT.Value

/-! The five upper objects and a finite band. The two truth tables
and the language are constructed for each width by Staged.Histories.
The sequence at an actual checked index is built by arithmetic
induction, using the same five upper objects throughout. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

noncomputable def present (w : World M X) : Presentation M X where
  read := w.read
  mem := w.mem
  onto x := ⟨w.quote x,w.read_quote x⟩
  sameDef := w.equality
  edgeDef := w.memDef

theorem nameDef (w : World M X) (i : Nat) :
    Definable₂ (fun e x => w.env e i = w.read x) := by
  have atSlot (e x : M) : w.env e i = w.read x ↔
      ∃ a, H6.Diagonal.Lookup e (num i) a ∧ w.read a = w.read x := by
    constructor
    · obtain ⟨a,h⟩ := H6.Diagonal.existsLookup e (num i)
      exact fun t => ⟨a,h,(w.ofLookup h).symm.trans t⟩
    rintro ⟨a,h,r⟩
    exact (w.ofLookup h).trans r
  simp only [Definable₂,atSlot]
  apply dp_ex
  exact dp_and (H6.Assignment.dpLookup (dt_var 1) (dt_const _) (dt_var 0))
    (app₂ w.equality (dt_var 0) (dt_var 2))

noncomputable def readAt (w : World M X) : Reader (present w) where
  holds := w.holds
  env := w.env
  put e i x := w.put e (num i) x
  defined := w.defined
  named := nameDef w
  edit := w.changeAt
  standard := w.standard
  neg := w.negAt
  imp := w.impAt
  all i := w.allAt (num i)

structure Levels (w : World M X) (l t V W e : X) : Prop where
  lower : G.Limit w.mem l
  upper : G.Limit w.mem t
  above : ∃ z, w.mem z l ∧ ∀ a, w.mem a z ↔ InOmega w.mem a
  order : w.mem l t
  source : H6.Rank.Stage w.mem l V
  target : H6.Rank.Stage w.mem t W
  maps : H6.FiniteGraph.Maps w.mem e V W
  transfer : Staged.Data w.mem V W e

variable {l t V W e a : X} {band : M → X → Prop}

theorem Levels.widths (p : Levels w l t V W e) : Matrix.Widths w.mem e V W := by
  let θ := Reading.snoc 5 (Reading.snoc 4 (Reading.snoc 3 (Reading.snoc 2
    (Reading.snoc 1 (fun _ => l) l) t) V) W) e
  have hist : Staged.Histories w.mem θ :=
    ⟨⟨p.lower,p.upper,p.source,p.target⟩,p.order,p.maps⟩
  exact hist.widths p.transfer

theorem Orbit.shorten (h : Orbit (present w) m l e a band) (lo : le n m) :
    Orbit (present w) n l e a band :=
  ⟨h.defined,h.first,h.start,fun i hi => h.next i (lt_of_lt_of_le hi lo)⟩

theorem Levels.valid (h : Levels w l t V W e) (put : Critical.Adjoin w.mem)
    (empty : ∃ z, ∀ x, ¬ w.mem x z) (orbit : Orbit (present w) m l e a band)
    (low : le n m) (issued : Runs (B.Raw.instanceCode B.embedding) n q) : w.Valid q := by
  obtain ⟨tape,path⟩ := (present w).path put empty n
  obtain ⟨b,last⟩ := path.total (le_refl _)
  apply (readAt w).accepts path issued last
  intro θ eq
  apply Matrix.holdsOfFields (l := l) (t := t) (V := V) (W := W) (e := e)
  rw [eq]
  exact ⟨path.natural (le_refl _) last,h.lower,h.upper,h.above,h.order,h.source,h.target,
    h.maps,h.widths,path.critical put (orbit.shorten low) last⟩

#print axioms readAt
#print axioms Levels.widths
#print axioms Levels.valid
end LTF.TOPBACK
