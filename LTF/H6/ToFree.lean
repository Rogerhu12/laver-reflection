import LTF.H6.Trim
import LTF.H6.Free
import LTF.H6.Negative

/-!
# Promotion from signed diagrams to partial decisions

Forget the visits at Boolean connectives. For an arbitrary completion
of the remaining leaves, induction below the original queried code
recovers the old answers on every smaller visited node. In particular
the quantifier bodies required by a retained decision still force
their old signs in every compatible completion.
-/
namespace LTF.H6.Free
open LTF.A.Model
open Diagonal (atom)
open Choice (Choices Trimmed)
variable {M : Type} [Ops M] {D : M → Prop} {W : Choices M}
variable {b p s yes no c e : M}

theorem leafTest : Definable (Leaf (M := M)) := by
  unfold Leaf atom pair S
  definable

variable [IsPA M]

theorem trimLeaves (p s : M) : ∃ yes no, Trimmed Leaf p s yes no :=
  Choice.trim leafTest p s

private theorem atLeaf (tr : Trimmed Leaf p s yes no) {k t : M}
    (h : Compatible yes no k e t) (ltc : lt c k) (leaf : Leaf c)
    (seen : mark p c e) : bit t c ↔ mark s c e := by
  have d := h.2 c ltc
  constructor
  · intro value
    exact Classical.byContradiction fun bad =>
      d.2 ((tr.2 _ _).mpr ⟨leaf,seen,bad⟩) value
  · exact fun value => d.1 ((tr.1 _ _).mpr ⟨leaf,seen,value⟩)

/-- Freeze the completion before PA induction. Definability of the
selector and domain is unnecessary. -/
theorem recovers (old : Choice.Mask D W b p s) (tr : Trimmed Leaf p s yes no)
    (seen : mark p c e) : Forces yes no c e (mark s c e) := by
  intro t comp
  let R := fun z => lt z (S c) → mark p z e → (bit t z ↔ mark s z e)
  have dr : Definable R := by
    unfold R mark bit pair S
    definable
  suffices R c from this (lt_succ_self _) seen
  apply strong_induction_on c dr
  intro z ih ltz hz
  obtain ⟨tag,_,conn,_⟩ := old z e hz
  cases tag with
  | eq i j => exact atLeaf tr comp ltz ⟨i,j,.inl rfl⟩ hz
  | mem i j => exact atLeaf tr comp ltz ⟨i,j,.inr (.inl rfl)⟩ hz
  | all i y => exact atLeaf tr comp ltz ⟨i,y,.inr (.inr rfl)⟩ hz
  | neg a =>
    obtain ⟨ha,sign⟩ := (conn a).1 rfl
    have lt := Choice.negSmall a
    have agree := ih a lt (lt_trans lt ltz) ha
    exact (comp.neg ltz).trans ((not_congr agree).trans sign.symm)
  | imp a d =>
    obtain ⟨ha,hd,sign⟩ := (conn a).2 d rfl
    have left := Choice.leftSmall 3 a d
    have right := Choice.rightSmall 3 a d
    have x := ih a left (lt_trans left ltz) ha
    have y := ih d right (lt_trans right ltz) hd
    exact (comp.imp ltz).trans ((imp_congr x y).trans sign.symm)

theorem forcedTrue (old : Choice.Mask D W b p s) (tr : Trimmed Leaf p s yes no)
    (seen : mark p c e) (sign : mark s c e) : Forces yes no c e True :=
  fun t comp => (recovers old tr seen t comp).trans (iff_true_intro sign)

theorem forcedFalse (old : Choice.Mask D W b p s) (tr : Trimmed Leaf p s yes no)
    (seen : mark p c e) (sign : ¬ mark s c e) : Forces yes no c e False :=
  fun t comp => (recovers old tr seen t comp).trans (iff_of_false sign id)

theorem promote (old : Choice.Mask D W b p s) (tr : Trimmed Leaf p s yes no) :
    Mask D W b yes no := by
  intro z v asserted
  have data : Leaf z ∧ mark p z v := by
    rcases asserted with pos|neg
    · obtain ⟨l,h,_⟩ := (tr.1 _ _).mp pos
      exact ⟨l,h⟩
    · obtain ⟨l,h,_⟩ := (tr.2 _ _).mp neg
      exact ⟨l,h⟩
  obtain ⟨_,atoms,_,bind⟩ := old _ _ data.2
  have yesAt : mark yes z v → mark s z v := fun h => ((tr.1 _ _).mp h).2.2
  have noAt : mark no z v → ¬ mark s z v := fun h => ((tr.2 _ _).mp h).2.2
  refine ⟨data.1,?_,?_⟩
  · have step {P : Prop} (eq : mark s z v ↔ P) : Asserts yes no z v P :=
      ⟨fun h => eq.mp (yesAt h),fun h a => noAt h (eq.mpr a)⟩
    intro i j x y hx hy
    have r := atoms i j x y hx hy
    exact ⟨fun q => step (r.1 q),fun q => step (r.2 q)⟩
  · intro i y q
    have r := bind i y q
    constructor
    · intro a x hx dx
      obtain ⟨w,next,hp,hs⟩ := r.1 (yesAt a) x hx dx
      exact ⟨w,next,forcedTrue old tr hp hs⟩
    · intro a
      obtain ⟨x,dx,hx,w,next,hp,hs⟩ := r.2 (noAt a)
      exact ⟨x,dx,hx,w,next,forcedFalse old tr hp hs⟩

theorem ofChoice (q : Choice.Positive D W c e) : Positive D W c e := by
  intro k
  obtain ⟨p,s,hp,hs,m⟩ := q k
  obtain ⟨u,v,tr⟩ := trimLeaves p s
  exact ⟨u,v,promote m tr,forcedTrue m tr hp hs⟩

theorem ofNegative (q : Choice.Negative D W c e) : Negative D W c e := by
  intro k
  obtain ⟨p,s,hp,hs,m⟩ := q k
  obtain ⟨u,v,tr⟩ := trimLeaves p s
  exact ⟨u,v,promote m tr,forcedFalse m tr hp hs⟩

theorem ofValid (q : Choice.Valid D W c) : Valid D W c :=
  fun v hv => ofChoice (q v hv)

#print axioms recovers
#print axioms ofChoice
#print axioms ofNegative
#print axioms ofValid
end LTF.H6.Free
