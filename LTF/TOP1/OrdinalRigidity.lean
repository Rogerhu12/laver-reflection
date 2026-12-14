import LTF.TOP1.BlockRigidity
import LTF.G.Instance

/-! T1-R: extend the block obstruction to every ordinal label.
The proof uses only PA-definability and preservation of the ordinal,
limit, and two successor tests. It does not assume a particular
formula for the proposed shift map. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem historyNext (i k : M) :
    G.Next HistoryRel (ord i k) (ord i (S k)) := by
  intro z
  constructor
  · intro h
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp h)
    rcases (nextView (show NextCode (ord i k) (ord i (S k)) from
      ⟨i,k,rfl,rfl⟩) (show OrdCode (ord a b) from ⟨a,b,rfl⟩)).mp
      (historyRel_ordinal.mp h) with eq | edge
    · exact .inr eq
    · exact .inl (historyRel_ordinal.mpr edge)
  · rintro (h | rfl)
    · obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp h)
      exact historyRel_ordinal.mpr ((nextView
        (show NextCode (ord i k) (ord i (S k)) from ⟨i,k,rfl,rfl⟩)
        (show OrdCode (ord a b) from ⟨a,b,rfl⟩)).mpr
          (.inr (historyRel_ordinal.mp h)))
    · exact historyRel_ordinal.mpr
        (Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩))

theorem historyNextUnique {i k j l : M}
    (h : G.Next HistoryRel (ord i k) (ord j l)) :
    ord j l = ord i (S k) := by
  apply ordinalRowsExt
  intro z
  exact (historyRel_row (show RowShape (ord j l) from
    .inl ⟨j,l,rfl⟩)).symm.trans ((h z).trans
    (((historyNext i k) z).symm.trans
      (historyRel_row (show RowShape (ord i (S k)) from .inl ⟨i,S k,rfl⟩))))

private theorem blockGraphDef (F : M → M → Prop) (df : Definable₂ F) :
    Definable₂ (fun i j => F (ord i (num 0)) (ord j (num 0))) := by
  unfold Names.ord pair
  definable

private theorem offsetGraphDef (F : M → M → Prop) (df : Definable₂ F) (i : M) :
    Definable (fun k => F (ord i k) (ord i k)) := by
  unfold Names.ord pair
  definable

/-- Rigidity for all internally indexed ordinal blocks and all
internal offsets, with no assumption that they are standard.
F can be the read relation of any proposed set graph with these tests. -/
theorem noDefinableOrdinalShift (F : M → M → Prop) (df : Definable₂ F)
    (H : M)
    (base : F (ord (num 0) (num 0)) (ord (num 0) (num 0)))
    (total : ∀ i k, lt i H → ∃ y, F (ord i k) y)
    (unique : ∀ x y z, F x y → F x z → y = z)
    (ordImage : ∀ i k y, F (ord i k) y → OrdCode y)
    (limitImage : ∀ x y, F x y → G.Limit HistoryRel x → G.Limit HistoryRel y)
    (limitNext : ∀ x y u v, F x u → F y v →
      NextLimitBlock x y → NextLimitBlock u v)
    (next : ∀ x y u v, F x u → F y v →
      G.Next HistoryRel x y → G.Next HistoryRel u v) :
    ∀ i k, lt i H → F (ord i k) (ord i k) := by
  let B := fun i j => F (ord i (num 0)) (ord j (num 0))
  have btotal (i : M) (hi : lt i H) : ∃ j, B i j := by
    rcases zero_or_succ i with rfl | ⟨n,rfl⟩
    · exact ⟨num 0,base⟩
    · obtain ⟨y,hy⟩ := total (S n) (num 0) hi
      obtain ⟨a,b,rfl⟩ := ordImage _ _ _ hy
      obtain ⟨_,rfl⟩ := (historyLimitIff _ _).mp
        (limitImage _ _ hy ((historyLimitIff _ _).mpr ⟨zero_lt_succ _,rfl⟩))
      exact ⟨a,hy⟩
  have bu (i j k : M) (a : B i j) (b : B i k) : j = k :=
    (Names.ord_inj (unique _ _ _ a b)).1
  intro i k hi
  obtain ⟨j,bj⟩ := btotal i hi
  have eq := noDefinableLimitShift B (blockGraphDef F df) H base btotal bu
    (fun _ _ _ _ a b h => limitNext _ _ _ _ a b h) i j hi bj
  have zero : F (ord i (num 0)) (ord i (num 0)) := eq ▸ bj
  apply induction_on k (offsetGraphDef F df i)
  · exact zero
  · intro n ih
    obtain ⟨y,hy⟩ := total i (S n) hi
    obtain ⟨a,b,rfl⟩ := ordImage _ _ _ hy
    have e := historyNextUnique (next _ _ _ _ ih hy (historyNext i n))
    exact e ▸ hy

private theorem readsAux (E : M → M → Prop) (de : Definable₂ E) (e : M) :
    Definable₂ (fun x y => G.Reads E e x y) := by
  unfold G.Reads G.OP G.Double
  definable

theorem graphReadsDef (e : M) :
    Definable₂ (fun x y => G.Reads HistoryRel e x y) :=
  readsAux _ historyRelDef e

theorem graphReadsUnique {e V W : M} (maps : G.MapsTo HistoryRel e V W)
    {x y z : M} (h : G.Reads HistoryRel e x y)
    (k : G.Reads HistoryRel e x z) : y = z := by
  obtain ⟨p,hp,op⟩ := h
  obtain ⟨a,b,ha,other⟩ := maps.1 p hp
  obtain ⟨rfl,_⟩ := G.op_unique op other
  obtain ⟨v,_,hv⟩ := maps.2.1 x ha
  exact (hv y ⟨p,hp,op⟩).trans (hv z k).symm

/-- The actual FirstMoved predicate cannot be supplied by a graph
on this ordinal carrier if it has these necessary transfer tests.
All hypotheses are explicit: this is not a proof about the final
independent PA formula or a completed H6 conversion. -/
theorem noFirstMovedAtBlock {H e V W : M} (hH : lt (num 0) H)
    (maps : G.MapsTo HistoryRel e V W)
    (source : ∀ i k, lt i H → HistoryRel (ord i k) V)
    (base : G.Reads HistoryRel e (ord (num 0) (num 0)) (ord (num 0) (num 0)))
    (ordImage : ∀ i k y, G.Reads HistoryRel e (ord i k) y → OrdCode y)
    (limitImage : ∀ x y, G.Reads HistoryRel e x y →
      G.Limit HistoryRel x → G.Limit HistoryRel y)
    (limitNext : ∀ x y u v, G.Reads HistoryRel e x u → G.Reads HistoryRel e y v →
      NextLimitBlock x y → NextLimitBlock u v)
    (next : ∀ x y u v, G.Reads HistoryRel e x u → G.Reads HistoryRel e y v →
      G.Next HistoryRel x y → G.Next HistoryRel u v) :
    ∀ a, ¬ G.FirstMoved HistoryRel e (ord H (num 0)) a := by
  intro a h
  obtain ⟨i,k,rfl,small⟩ := Names.mem_ord.mp (historyRel_ordinal.mp h.1)
  have hi : lt i H := small.resolve_right (fun p => not_lt_zero _ p.2)
  have fixed := noDefinableOrdinalShift _ (graphReadsDef e) H base
    (fun i k h => ⟨_,(maps.2.1 _ (source i k h)).choose_spec.1⟩)
    (fun _ _ _ a b => graphReadsUnique maps a b) ordImage limitImage limitNext next i k hi
  exact h.2.2.1 fixed

#print axioms historyNext
#print axioms noDefinableOrdinalShift
#print axioms graphReadsDef
#print axioms noFirstMovedAtBlock
end LTF.TOP1.RankNames
