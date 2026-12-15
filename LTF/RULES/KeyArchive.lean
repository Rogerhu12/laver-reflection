import LTF.RULES.RankBoolean

/-! An internally finite archive records source universal codes at
one root assignment. A repair retains every entry of degree at most
the new degree and adds the new source. Value-key aliases share one
proved source degree, independently of their arithmetic key codes. -/
namespace LTF.RULES.KeyArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {archive out e f c d key chosen r s j cut : M}

def Low (r c : M) := ∃ s, Degree c s ∧ le s r

theorem lowDefined (r : M) : Definable (Low r) := by
  unfold Definable Low
  apply dp_ex
  exact dp_and (app₂ KeyDegree.defined (dt_var 1) (dt_var 0))
    (dp_or (dp_lt (dt_var 0) (dt_const r)) (dp_eq (dt_var 0) (dt_const r)))

def Update (archive r c out : M) :=
  ∀ d, bit out d ↔ (bit archive d ∧ Low r d) ∨ d = c

theorem updateDefined (r c : M) : Definable₂ (fun archive out => Update archive r c out) := by
  unfold Definable₂ Update
  apply dp_all
  exact dp_iff (dp_bit (dt_var 2) (dt_var 0))
    (dp_or (dp_and (dp_bit (dt_var 1) (dt_var 0))
      (app₁ (lowDefined r) (dt_var 0))) (dp_eq (dt_var 0) (dt_const c)))

theorem trimAdd (archive r c : M) : ∃ out, Update archive r c out := by
  have defined : Definable (fun d : M => (bit archive d ∧ Low r d) ∨ d = c) := by
    unfold Definable
    exact dp_or (dp_and (dp_bit (dt_const archive) (dt_var 0))
      (app₁ (lowDefined r) (dt_var 0))) (dp_eq (dt_var 0) (dt_const c))
  obtain ⟨out,reads,_⟩ := Names.code_of defined (S (add archive c)) (by
    intro d given
    rcases given with ⟨hit,_⟩ | equal
    · exact lt_trans (lt_of_lt_of_le (Names.bit_lt hit) (le_add_right archive c))
        (lt_succ_self _)
    · subst d
      exact lt_of_le_of_lt (le_add_left archive c) (lt_succ_self _))
  exact ⟨out,reads⟩

def Heads (j cut archive : M) :=
  ∀ c, bit archive c → lt c cut ∧ ∃ a, WF a ∧ c = atom 4 j a

theorem headsDefined (j cut : M) : Definable (Heads j cut) := by
  unfold Definable Heads atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Heads.formed (heads : Heads j cut archive) (hit : bit archive c) : WF c := by
  obtain ⟨_,a,wf,rfl⟩ := heads c hit
  exact RawTree.wfAllIntro j wf

theorem emptyHeads (j cut : M) : Heads j cut (num 0 : M) :=
  fun c hit => (not_lt_zero _ (Names.bit_lt hit)).elim

theorem Update.heads (update : Update archive r c out)
    (heads : Heads j cut archive) (small : lt c cut)
    (head : ∃ a, WF a ∧ c = atom 4 j a) : Heads j cut out := by
  intro d hit
  rcases (update d).mp hit with ⟨old,_⟩ | rfl
  · exact heads d old
  · exact ⟨small,head⟩


/-- All universal binders other than the selected filter binder may
share one archive. No separate archive per remaining binder is used. -/
def OtherHeads (i cut archive : M) :=
  ∀ c, bit archive c → lt c cut ∧
    ∃ j a, j ≠ i ∧ WF a ∧ c = atom 4 j a

theorem otherHeadsDefined (i cut : M) : Definable (OtherHeads i cut) := by
  unfold Definable OtherHeads atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem OtherHeads.formed {i : M}
    (heads : OtherHeads i cut archive) (hit : bit archive c) : WF c := by
  obtain ⟨_,j,a,_,wf,rfl⟩ := heads c hit
  exact RawTree.wfAllIntro j wf

theorem emptyOtherHeads (i cut : M) : OtherHeads i cut (num 0 : M) :=
  fun c hit => (not_lt_zero _ (Names.bit_lt hit)).elim

theorem Update.otherHeads {i : M} (update : Update archive r c out)
    (heads : OtherHeads i cut archive) (small : lt c cut)
    (head : ∃ j a, j ≠ i ∧ WF a ∧ c = atom 4 j a) :
    OtherHeads i cut out := by
  intro d hit
  rcases (update d).mp hit with ⟨old,_⟩ | rfl
  · exact heads d old
  · exact ⟨small,head⟩

def Image (e archive key : M) :=
  ∃ c, bit archive c ∧ WF c ∧ Key.Graph (num 0) e c key

theorem imageDefined (e : M) : Definable₂ (Image e) := by
  unfold Definable₂ Image
  apply dp_ex
  apply dp_and
  · exact dp_bit (dt_var 1) (dt_var 0)
  apply dp_and
  · exact app₁ NormImages.wfDefined (dt_var 0)
  exact app₄ Key.defGraph (dt_const (num 0)) (dt_const e) (dt_var 0) (dt_var 2)

theorem imageDef (e archive : M) : Definable (Image e archive) := by
  unfold Definable
  exact app₂ (imageDefined e) (dt_const archive) (dt_var 0)

/-- The whole key image has an actual finite code even when keys are
arithmetically much larger than the archived source codes. -/
theorem imageCode (e archive : M) :
    ∃ code, ∀ key, bit code key ↔ Image e archive key := by
  obtain ⟨bound,small⟩ := CodeMap.bounded (Key.defined (num 0) e)
    (Key.morphism (num 0) e) archive
  obtain ⟨code,reads,_⟩ := Names.code_of (imageDef e archive) bound (by
    rintro key ⟨c,hit,_,graph⟩
    exact small c key (Names.bit_lt hit) graph)
  exact ⟨code,reads⟩

def Rank (e archive key r : M) :=
  ∃ c, bit archive c ∧ WF c ∧ Key.Graph (num 0) e c key ∧ Degree c r

theorem rankDefined (e archive : M) : Definable₂ (Rank e archive) := by
  unfold Definable₂ Rank
  apply dp_ex
  apply dp_and
  · exact dp_bit (dt_const archive) (dt_var 0)
  apply dp_and
  · exact app₁ NormImages.wfDefined (dt_var 0)
  exact dp_and
    (app₄ Key.defGraph (dt_const (num 0)) (dt_const e) (dt_var 0) (dt_var 1))
    (app₂ KeyDegree.defined (dt_var 0) (dt_var 2))

theorem rankUnique {archive' : M}
    (left : Rank e archive key r) (right : Rank f archive' key s) : r = s := by
  obtain ⟨a,_,wa,ga,ra⟩ := left
  obtain ⟨b,_,_,gb,rb⟩ := right
  exact Key.measureCoincide wa ga gb ra rb

theorem Image.ranked (image : Image e archive key) : ∃ r, Rank e archive key r := by
  obtain ⟨c,hit,wf,graph⟩ := image
  obtain ⟨r,degree⟩ := KeyDegree.total c
  exact ⟨r,c,hit,wf,graph,degree⟩

theorem Update.imageCases (update : Update archive r c out)
    (origin : Key.Graph (num 0) e c chosen) (image : Image e out key) :
    Image e archive key ∨ key = chosen := by
  obtain ⟨d,hit,wf,graph⟩ := image
  rcases (update d).mp hit with ⟨old,_⟩ | equal
  · exact .inl ⟨d,old,wf,graph⟩
  · subst d
    exact .inr (Key.unique graph origin)

theorem Update.inserted (update : Update archive r c out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen) :
    Image e out chosen :=
  ⟨c,(update c).mpr (.inr rfl),formed,origin⟩

/-- A key's membership after trimming is controlled by its source
degree, regardless of which assignment supplies its representative. -/
theorem Update.images (update : Update archive r c out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen)
    (wf : WF d) (degree : Degree d s) (graph : Key.Graph (num 0) f d key) :
    Image e out key ↔ (Image e archive key ∧ le s r) ∨ key = chosen := by
  constructor
  · rintro ⟨a,hit,wa,other⟩
    rcases (update a).mp hit with ⟨old,q,rank,small⟩ | equal
    · have same := Key.measureCoincide wf graph other degree rank
      exact .inl ⟨⟨a,old,wa,other⟩,same.symm ▸ small⟩
    · subst a
      exact .inr (Key.unique other origin)
  · rintro (⟨⟨a,hit,wa,other⟩,small⟩ | equal)
    · obtain ⟨q,rank⟩ := KeyDegree.total a
      have same := Key.measureCoincide wf graph other degree rank
      exact ⟨a,(update a).mpr (.inl ⟨hit,q,rank,same ▸ small⟩),wa,other⟩
    · subst key
      exact update.inserted formed origin

theorem Update.atOrBelow (update : Update archive r c out)
    (formed : WF c) (origin : Key.Graph (num 0) e c chosen)
    (wf : WF d) (degree : Degree d s) (small : le s r)
    (graph : Key.Graph (num 0) f d key) (different : key ≠ chosen) :
    Image e out key ↔ Image e archive key := by
  have exactImage := update.images formed origin wf degree graph
  constructor
  · intro image
    rcases exactImage.mp image with ⟨old,_⟩ | equal
    · exact old
    · exact (different equal).elim
  · exact fun old => exactImage.mpr (.inl ⟨old,small⟩)

theorem Update.lowImage (update : Update archive r c out)
    (formed : WF c) (root : Degree c r)
    (origin : Key.Graph (num 0) e c chosen)
    (member : RankSlice.Family r d) (graph : Key.Graph (num 0) f d key) :
    Image e out key ↔ Image e archive key := by
  obtain ⟨wf,s,degree,small⟩ := member
  apply update.atOrBelow formed origin wf degree (.inl small) graph
  intro equal
  have same := Key.measureCoincide formed origin (equal ▸ graph) root degree
  exact lt_irrefl r (same.symm ▸ small)

#print axioms trimAdd
#print axioms imageCode
#print axioms rankUnique
#print axioms Update.images
#print axioms Update.lowImage
end LTF.RULES.KeyArchive
