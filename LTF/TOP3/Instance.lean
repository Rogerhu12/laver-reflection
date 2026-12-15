import LTF.TOP3.Enumerate
import LTF.TOP2.Language
import LTF.TOP2.Table

/-!
# Extracting fixed formulas from agreement

Use the actual full Tarski table on each side to interpret the same
tagged tree. This is a consequence of transfer at all widths, not an
argument for the existence of the tables or for internal transfer.
-/
namespace LTF.TOP3.Enumerate
open LTF.B.ArithGraph (Entry InOmega)
open LTF.G.Numerals (Kit)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Agree transport_at single valuesAt)
open LTF.TOP3.Separator (Obj Inside)
open LTF.B.Fm (Holds setAt)
open LTF.TOP2 (FullTable Language Generated AllValue)
variable {α : Type} {r : α → α → Prop} {K : Kit r} {n : Nat}
  {F V W S T e : α}

theorem generated (lang : Generated r (K.num n) F) (p : B.Fm)
    (room : depth p ≤ n) : r (encode K p) F := by
  induction p with
  | eq i j =>
    rw [depth] at room
    exact lang.1 _ _ _ ⟨low K (i := i) (by omega),
      low K (i := j) (by omega),.inl (binary K 0 _ _)⟩
  | mem i j =>
    rw [depth] at room
    exact lang.1 _ _ _ ⟨low K (i := i) (by omega),
      low K (i := j) (by omega),.inr (binary K 1 _ _)⟩
  | neg p ih => exact lang.2.1 _ _ ⟨ih room,tagged K 2 _⟩
  | imp p q ih jh =>
    rw [depth] at room
    exact lang.2.2.1 _ _ _ ⟨ih (by omega),jh (by omega),binary K 3 _ _⟩
  | all i p ih =>
    rw [depth] at room
    exact lang.2.2.2 _ _ _ ⟨low K (i := i) (by omega),ih (by omega),binary K 4 _ _⟩

theorem read (lang : Generated r (K.num n) F) (table : FullTable r (K.num n) V F S)
    (p : B.Fm) (room : depth p ≤ n) {θ : Nat → Obj r V} {s : α}
    (list : Lists K n θ s) :
    Entry r S (encode K p) s ↔ Holds (Inside r V) θ p := by
  induction p generalizing θ s with
  | eq i j =>
    rw [depth] at room
    have hi : i < n := by omega
    have hj : j < n := by omega
    have rule := (table.2 s list.maps).1 _ _ _
      ⟨low K hi,low K hj,binary K 0 (K.num i) (K.num j)⟩
    have value := valuesAt Eq (single list.maps.1) (list.atIndex i hi) (list.atIndex j hj)
    exact (rule.trans value).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem i j =>
    rw [depth] at room
    have hi : i < n := by omega
    have hj : j < n := by omega
    have rule := (table.2 s list.maps).2.1 _ _ _
      ⟨low K hi,low K hj,binary K 1 (K.num i) (K.num j)⟩
    exact rule.trans (valuesAt r (single list.maps.1) (list.atIndex i hi) (list.atIndex j hj))
  | neg p ih =>
    have rule := (table.2 s list.maps).2.2.1 _ _
      ⟨generated lang p room,tagged K 2 (encode K p)⟩
    exact rule.trans (not_congr (ih room list))
  | imp p q ih jh =>
    rw [depth] at room
    have hp : depth p ≤ n := by omega
    have hq : depth q ≤ n := by omega
    have rule := (table.2 s list.maps).2.2.2.1 _ _ _
      ⟨generated lang p hp,generated lang q hq,binary K 3 (encode K p) (encode K q)⟩
    exact rule.trans (imp_congr (ih hp list) (jh hq list))
  | all i p ih =>
    rw [depth] at room
    have hi : i < n := by omega
    have hp : depth p ≤ n := by omega
    have rule := (table.2 s list.maps).2.2.2.2 _ _ _
      ⟨low K hi,generated lang p hp,binary K 4 (K.num i) (encode K p)⟩
    apply rule.trans
    change AllValue r (K.num n) V S s (K.num i) (encode K p) ↔
      ∀ x, Holds (Inside r V) (setAt θ i x) p
    constructor
    · intro h x
      have new := listed K n (setAt θ i x)
      exact (ih hp new).mp (h _ ⟨new.maps,list.off i x⟩)
    · intro h t ht
      obtain ⟨x,new⟩ := list.update hi ht.1 ht.2
      exact (ih hp new).mpr (h x)

theorem atWidth (maps : Maps r e V W) (lang : Language r (K.num n) F)
    (src : FullTable r (K.num n) V F S) (tgt : FullTable r (K.num n) W F T)
    (agree : Agree r e (K.num n) V W F S T)
    (θ : Nat → Obj r V) (η : Nat → Obj r W)
    (paired : ∀ i, i < n → Entry r e (θ i).val (η i).val) :
    ∀ p, depth p ≤ n → (Holds (Inside r V) θ p ↔ Holds (Inside r W) η p) := by
  have srcList := listed K n θ
  obtain ⟨t,ok,move,all⟩ := agree _ srcList.maps
  have tgtList : Lists K n η t :=
    ⟨ok,fun i hi => transport_at move (single srcList.maps.1) (single maps.1)
      (low K hi) (srcList.atIndex i hi) (paired i hi)⟩
  intro p hp
  exact (read lang.1 src p hp srcList).symm.trans
    ((all _ (generated lang.1 p hp)).trans (read lang.1 tgt p hp tgtList))

def Tables (r : α → α → Prop) (e V W : α) :=
  ∀ n, InOmega r n → ∃ F S T, Language r n F ∧ FullTable r n V F S ∧
    FullTable r n W F T ∧ Agree r e n V W F S T

theorem instanceAt (K : Kit r) (maps : Maps r e V W) (all : Tables r e V W)
    (θ : Nat → Obj r V) (η : Nat → Obj r W)
    (related : ∀ i, Entry r e (θ i).val (η i).val) (p : B.Fm) :
    Holds (Inside r V) θ p ↔ Holds (Inside r W) η p := by
  obtain ⟨F,S,T,l,s,t,a⟩ := all _ (natural K (depth p))
  exact atWidth maps l s t a θ η (fun i _ => related i) p (Nat.le_refl _)

theorem separator (K : Kit r) (maps : Maps r e V W) (all : Tables r e V W) :
    Separator.Across r V W e :=
  fun θ η related => (instanceAt K maps all θ η related Separator.test.body).mp

#print axioms atWidth
#print axioms instanceAt
#print axioms separator
end LTF.TOP3.Enumerate
