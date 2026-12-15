import LTF.RULES.LongTrialOldOrdinal

/-! Pull an ordinal match back to the earlier support of its
representative. A positive-grade representative has all its children
on one strictly smaller support. The argument descends on support,
not on the length of the trial. -/
namespace LTF.RULES.LongTrial.Guard
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag comparable)
open LTF.TOP3.Command.Names (Ok Depth Fits)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

private theorem supportDef (g : Graded P raw rank m) (p : Env.Finite P b) (v : M) :
    Definable (fun u => lt u v → ∀ x i k, P.ok u x → Ok s v (ord i k) →
      Full p raw v x (ord i k) → lt i u ∧ Fits u k) := by
  unfold Definable Ok ord
  repeat' first
    | apply (fullDef g p).dp
    | apply app₂ p.dom
    | apply app₂ (Names.depthDef v)
    | apply app₂ Names.fitsDef
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_const
    | apply dt_var

variable (G : Graded P raw rank m) (base : le h s)
include G base

theorem support (earlier : lt u v) (a : P.ok u x) (q : Ok s v (ord i k))
    (e : Full p raw v x (ord i k)) : Ok s u (ord i k) := by
  refine ⟨lt_trans earlier q.1,?_⟩
  suffices lt u v → ∀ x i k, P.ok u x → Ok s v (ord i k) →
      Full p raw v x (ord i k) → lt i u ∧ Fits u k by
    obtain ⟨l,h⟩ := this earlier x i k a q e
    exact Names.ordFits _ l h
  apply strong_induction_on u (supportDef G p v)
  intro u ih high x i k ox old eq
  rcases zero_le (rank x) with pos|zero
  · obtain ⟨t,small,children⟩ := G.finiteSupport ox pos
    have before := lt_trans small high
    have visible (j l : M) (oj : Ok s v (ord j l)) (edge : mem (ord j l) (ord i k)) :
        lt j t ∧ Fits t l := by
      obtain ⟨y,r,f⟩ :=
        (eq.now base).2 _ ((G.base.entry old _).mpr ⟨oj,edge⟩)
      exact ih t small before y j l (children v y eq.unpack.2.1 r) oj f
    have first : lt i u := by
      apply Classical.byContradiction
      intro no
      have avail : Ok s v (ord t (num 0)) :=
        ⟨old.1,Names.ordDepth _ before (lt_of_le_of_lt (zero_le _) high)⟩
      exact lt_irrefl _ (visible _ _ avail
        (comparable.mpr (.inl (lt_of_lt_of_le small (le_of_not_lt no))))).1
    refine ⟨first,Names.fits_iff.mpr ?_⟩
    apply Classical.byContradiction
    intro no
    have growth := lt_of_lt_of_le (Names.widthNext t) (Names.widthMono (succ_le_of_lt small))
    have avail : Ok s v (ord i (Names.width t)) :=
      ⟨old.1,Names.ordFits _ (lt_trans first high)
        ((Names.fits_iff.mpr growth).mono (le_of_lt high))⟩
    have step := lt_of_lt_of_le growth (le_of_not_lt no)
    exact lt_irrefl _ (Names.fits_iff.mp (visible _ _ avail
      (comparable.mpr (.inr ⟨rfl,step⟩))).2)
  have dep := (G.base.first.mp ⟨ox,zero.symm⟩).2
  rw [oldOrdinal G base high dep old eq] at dep
  exact dep.ordBound

#print axioms support
end LTF.RULES.LongTrial.Guard
