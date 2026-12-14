import LTF.RULES.KeyArchive
import LTF.RULES.PartialBound

/-! A finite archive may have entries at different assignments.
It stores source pairs and bounds their actual key image internally.
Trimming compares source degrees; it does not compare key codes. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open KeyArchive (Low lowDefined)
variable {M : Type} [Ops M] [IsPA M]
variable {archive out e f c d key chosen r s cut : M}

def Update (archive r c e out : M) :=
  ∀ d f, mark out d f ↔
    (mark archive d f ∧ Low r d) ∨ (d = c ∧ f = e)

theorem updateDefined (r c e : M) :
    Definable₂ (fun archive out => Update archive r c e out) := by
  unfold Definable₂ Update
  apply dp_all
  apply dp_all
  exact dp_iff (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
    (dp_or (dp_and (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
      (app₁ (lowDefined r) (dt_var 1)))
      (dp_and (dp_eq (dt_var 1) (dt_const c))
        (dp_eq (dt_var 0) (dt_const e))))

theorem trimAdd (archive r c e : M) : ∃ out, Update archive r c e out := by
  let P := fun z : M => ∃ d f, z = pair d f ∧
    ((mark archive d f ∧ Low r d) ∨ (d = c ∧ f = e))
  have defined : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (dp_or (dp_and (dp_mark (dt_const archive) (dt_var 1) (dt_var 0))
        (app₁ (lowDefined r) (dt_var 1)))
        (dp_and (dp_eq (dt_var 1) (dt_const c))
          (dp_eq (dt_var 0) (dt_const e))))
  obtain ⟨out,reads,_⟩ := Names.code_of defined
    (S (add archive (pair c e))) (by
      rintro z ⟨d,f,equal,hit⟩
      subst z
      rcases hit with ⟨old,_⟩ | ⟨sameCode,sameEnv⟩
      · exact lt_trans
          (lt_of_lt_of_le (Names.bit_lt old) (le_add_right archive (pair c e)))
          (lt_succ_self _)
      · subst d f
        exact lt_of_le_of_lt (le_add_left archive (pair c e)) (lt_succ_self _))
  refine ⟨out,?_⟩
  intro d f
  change bit out (pair d f) ↔ _
  rw [reads]
  constructor
  · rintro ⟨a,g,eq,hit⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact hit
  · exact fun hit => ⟨d,f,rfl,hit⟩

/-- The bound is on the stored pair, so both source coordinates are
internally finite. The binder itself remains unrestricted. -/
def Heads (cut archive : M) :=
  ∀ c e, mark archive c e → lt (pair c e) cut ∧
    ∃ j a, WF a ∧ c = atom 4 j a

theorem headsDefined (cut : M) : Definable (Heads cut) := by
  unfold Definable Heads atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Heads.formed (heads : Heads cut archive) (hit : mark archive c e) : WF c := by
  obtain ⟨_,j,a,wf,rfl⟩ := heads c e hit
  exact RawTree.wfAllIntro j wf

theorem emptyHeads (cut : M) : Heads cut (num 0 : M) :=
  fun c e hit => (not_lt_zero _ (Names.bit_lt hit)).elim

theorem Update.heads (update : Update archive r c e out)
    (heads : Heads cut archive) (small : lt (pair c e) cut)
    (head : ∃ j a, WF a ∧ c = atom 4 j a) : Heads cut out := by
  intro d f hit
  rcases (update d f).mp hit with ⟨old,_⟩ | ⟨rfl,rfl⟩
  · exact heads d f old
  · exact ⟨small,head⟩

def Image (archive key : M) :=
  ∃ c e, mark archive c e ∧ WF c ∧ Key.Graph (num 0) e c key

theorem imageDefined : Definable₂ (Image (M := M)) := by
  unfold Definable₂ Image
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_mark (dt_var 2) (dt_var 1) (dt_var 0))
    (dp_and (app₁ NormImages.wfDefined (dt_var 1))
      (app₄ Key.defGraph (dt_const (num 0)) (dt_var 0) (dt_var 1) (dt_var 3)))

theorem imageDef (archive : M) : Definable (Image archive) := by
  unfold Definable
  exact app₂ imageDefined (dt_const archive) (dt_var 0)

private def PairGraph (z key : M) :=
  ∃ c e, z = pair c e ∧ Key.Graph (num 0) e c key

private theorem pairGraphDefined : Definable₂ (PairGraph (M := M)) := by
  unfold Definable₂ PairGraph
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
    (app₄ Key.defGraph (dt_const (num 0)) (dt_var 0) (dt_var 1) (dt_var 3))

private theorem pairGraphUnique {z a b : M}
    (first : PairGraph z a) (second : PairGraph z b) : a = b := by
  obtain ⟨c,e,eq,left⟩ := first
  obtain ⟨d,f,other,right⟩ := second
  obtain ⟨rfl,rfl⟩ := pair_inj (eq.symm.trans other)
  exact Key.unique left right

theorem keyBound (archive : M) :
    ∃ bound, ∀ c e key, mark archive c e →
      Key.Graph (num 0) e c key → lt key bound := by
  obtain ⟨bound,small⟩ := CodeMap.partialBounded pairGraphDefined
    (fun left right => pairGraphUnique left right) archive
  exact ⟨bound,fun c e key hit graph =>
    small (pair c e) key (Names.bit_lt hit) ⟨c,e,rfl,graph⟩⟩

theorem imageCode (archive : M) :
    ∃ code, ∀ key, bit code key ↔ Image archive key := by
  obtain ⟨bound,small⟩ := keyBound archive
  obtain ⟨code,reads,_⟩ := Names.code_of (imageDef archive) bound (by
    rintro key ⟨c,e,hit,_,graph⟩
    exact small c e key hit graph)
  exact ⟨code,reads⟩

def Rank (archive key r : M) :=
  ∃ c e, mark archive c e ∧ WF c ∧
    Key.Graph (num 0) e c key ∧ Degree c r

theorem rankDefined (archive : M) : Definable₂ (Rank archive) := by
  unfold Definable₂ Rank
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_mark (dt_const archive) (dt_var 1) (dt_var 0))
    (dp_and (app₁ NormImages.wfDefined (dt_var 1))
      (dp_and (app₄ Key.defGraph (dt_const (num 0)) (dt_var 0) (dt_var 1) (dt_var 2))
        (app₂ KeyDegree.defined (dt_var 1) (dt_var 3))))

theorem rankUnique {other : M}
    (left : Rank archive key r) (right : Rank other key s) : r = s := by
  obtain ⟨a,e,_,wa,ga,ra⟩ := left
  obtain ⟨b,f,_,_,gb,rb⟩ := right
  exact Key.measureCoincide wa ga gb ra rb

theorem Image.ranked (image : Image archive key) : ∃ r, Rank archive key r := by
  obtain ⟨c,e,hit,wf,graph⟩ := image
  obtain ⟨r,degree⟩ := KeyDegree.total c
  exact ⟨r,c,e,hit,wf,graph,degree⟩

theorem Update.imageCases (update : Update archive r c e out)
    (origin : Key.Graph (num 0) e c chosen) (image : Image out key) :
    Image archive key ∨ key = chosen := by
  obtain ⟨d,f,hit,wf,graph⟩ := image
  rcases (update d f).mp hit with ⟨old,_⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨d,f,old,wf,graph⟩
  · exact .inr (Key.unique graph origin)

theorem Update.inserted (update : Update archive r c e out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen) :
    Image out chosen :=
  ⟨c,e,(update c e).mpr (.inr ⟨rfl,rfl⟩),formed,origin⟩

theorem Update.images (update : Update archive r c e out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen)
    (wf : WF d) (degree : Degree d s) (graph : Key.Graph (num 0) f d key) :
    Image out key ↔ (Image archive key ∧ le s r) ∨ key = chosen := by
  constructor
  · rintro ⟨a,g,hit,wa,other⟩
    rcases (update a g).mp hit with ⟨old,q,rank,small⟩ | ⟨rfl,rfl⟩
    · have same := Key.measureCoincide wf graph other degree rank
      exact .inl ⟨⟨a,g,old,wa,other⟩,same.symm ▸ small⟩
    · exact .inr (Key.unique other origin)
  · rintro (⟨⟨a,g,hit,wa,other⟩,small⟩ | equal)
    · obtain ⟨q,rank⟩ := KeyDegree.total a
      have same := Key.measureCoincide wf graph other degree rank
      exact ⟨a,g,(update a g).mpr (.inl ⟨hit,q,rank,same ▸ small⟩),wa,other⟩
    · subst key
      exact update.inserted formed origin

theorem Update.atOrBelow (update : Update archive r c e out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen)
    (wf : WF d) (degree : Degree d s) (small : le s r)
    (graph : Key.Graph (num 0) f d key) (different : key ≠ chosen) :
    Image out key ↔ Image archive key := by
  have exactImage := update.images formed origin wf degree graph
  constructor
  · intro image
    rcases exactImage.mp image with ⟨old,_⟩ | equal
    · exact old
    · exact (different equal).elim
  · exact fun old => exactImage.mpr (.inl ⟨old,small⟩)

theorem Update.lowImage (update : Update archive r c e out)
    (formed : WF c) (root : Degree c r)
    (origin : Key.Graph (num 0) e c chosen)
    (member : RankSlice.Family r d) (graph : Key.Graph (num 0) f d key) :
    Image out key ↔ Image archive key := by
  obtain ⟨wf,s,degree,small⟩ := member
  apply update.atOrBelow formed origin wf degree (.inl small) graph
  intro equal
  have same := Key.measureCoincide formed origin (equal ▸ graph) root degree
  exact lt_irrefl r (same.symm ▸ small)

#print axioms trimAdd
#print axioms keyBound
#print axioms imageCode
#print axioms Update.images
#print axioms Update.lowImage
end LTF.RULES.MultiArchive
