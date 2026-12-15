import LTF.TOP3.FullSelected

/-! The two-edge relation is itself a family of rows. Store its
section at the last coordinate, using only names available at the
first coordinate of each image. -/
namespace LTF.DESCENT.Flat
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity hiding Assign finite
open LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w u o : Assign c g p d}

def two (raw : Tri M) (i z a : M) := ∃ x, raw i x a ∧ raw i z x

theorem twice (f : Rows P raw) : Rows P (two raw) where
  graph := by
    unfold Definable₄ two
    apply dp_ex
    exact dp_and (f.dp (dt_var 1) (dt_var 0) (dt_var 3))
      (f.dp (dt_var 1) (dt_var 2) (dt_var 0))
  member := by
    rintro _ _ _ ok ⟨_,a,b⟩
    exact f.member (f.member ok a) b
  move := by
    rintro _ _ _ _ ok row small ⟨_,a,b⟩
    exact ⟨_,f.move ok row small a,f.move (f.member ok a) row small b⟩
  up := by
    rintro _ _ _ _ ok le sm ⟨_,a,b⟩
    exact ⟨_,f.up ok le sm a,f.up (f.member ok a) le sm b⟩

theorem sectionFamily (p : Env.Finite P b) (f : Rows P raw)
    (loc : Relative.Local P) (ok : P.ok i a) :
    Relative.Family P i (sectionRow P raw i a) where
  defin := sectionDef p f i a
  small := by
    rintro _ _ ⟨row,lim,r⟩
    exact ⟨row,lim,f.member (P.valid ok row lim) r⟩
  congr := by
    rintro j k x row nxt eq ⟨_,lim,r⟩
    refine ⟨nxt,?_,?_⟩
    · rwa [← eq i (le_refl _)]
    rwa [← eq i (le_refl _),← loc.congr ok row nxt lim eq]
  move := by
    rintro j q k x row comp lim ⟨prior,small,r⟩
    refine ⟨comp.row row prior,lim,?_⟩
    rw [← P.mul ok row prior comp lim,comp.action]
    rw [comp.action] at lim
    exact f.move (P.valid ok prior small) row lim r

abbrev family (w : Assign c g p d) (a : M) :=
  trim T (w.col H) (sectionRow (slots g p) (two raw) (w.col (num 0)) a)

abbrev Stored (w : Assign c g p d) (a y : M) :=
  Represents g p (w.col H) (family w a) y

theorem store (w : Assign c g p d) (bound : le (num 2) H)
    (sm : lt (S (w.col H)) s) (ok : (slots g p).ok (w.col (num 0)) a) :
    ∃ y, Stored w a y := by
  have f := sectionFamily (finite g p) (twice (restrictedRows g p)) (restrictedLocal g p) ok
  have l := w.front.mono (zero_le _) (le_refl _)
  exact collectLow g (trimRows f l) (twoSteps w.front bound) (le_trans w.front.start l) sm
    (fun _ _ r => (f.small r.2).2.2)

#print axioms store
end LTF.DESCENT.Flat
