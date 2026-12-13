import LTF.B.FromTape.Shift
import LTF.B.FromTape.Pad

/-! The same certificate gives both safe specialization graphs.
At an old binder for x the forward scan stops. The reverse scan
descends inside this unchanged subtree using its strict name bound. -/
namespace LTF.B.FromTape.Fresh
open LTF.A.Model
open Source (equal member impS negS allS Change)
open LTF.B.FromTape.Syntax (Formed)

variable {M : Type} [Ops M] {x t a b i j u v : M}

private def Low (t a : M) := lt a t ∧ Formed a
private def Image (x t b : M) := ∃ a, Shift x t a b
private def Back (x t b a : M) := Shift x t a b ∨ (a = b ∧ Low t b)

private theorem low_def (t : M) : Definable (Low t) := by
  have w := Syntax.formed_def (M := M)
  unfold Low
  definable

private theorem image_def (x t : M) : Definable (Image x t) := by
  have r := definableShift x t
  unfold Image
  definable

variable [IsPA M]

private theorem smaller {k : Nat} (h : lt (H.pack k [i,j]) t) : i ≠ t ∧ lt j t := by
  have l : lt i t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  exact ⟨fun e => lt_irrefl t (e ▸ l),
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h⟩

private theorem atom {a i j : M} (h : lt a t) (e : Source.IsAtom a i j) : i ≠ t ∧ j ≠ t := by
  have r : ∀ k, lt (H.pack k [i,j]) t → i ≠ t ∧ j ≠ t := by
    intro k hk
    have g := smaller hk
    exact ⟨g.1,fun e => lt_irrefl t (e ▸ g.2)⟩
  rcases e with rfl|rfl
  · exact r 0 h
  · exact r 1 h

private theorem descend (h : Low t a) : Syntax.Shape (Low t) a :=
  Syntax.map (Syntax.unfolded h.2) (fun _ e w => ⟨lt_trans e h.1,w⟩)

private theorem firstSafe (x t : M) : Absence.Permitted x t (Low t) := by
  refine ⟨low_def t,?_⟩
  intro n hn
  rcases descend hn with r|r|r|⟨i,a,rfl,h⟩
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr (.inl r))
  · exact .inr (.inr (.inr ⟨i,a,rfl,.inr ⟨h,fun e => ((smaller (k := 4) hn.1).1 e).elim⟩⟩))

private theorem inverseName (h : Change x t i u) (e : i ≠ t) : Change t x u i := by
  rcases h with ⟨rfl,rfl⟩|⟨_,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨e,rfl⟩

private theorem reverseGraph (x t : M) : Replacement.Graph t x (Back x t) := by
  constructor
  · have r := definableShift x t
    have l := low_def t
    unfold Definable₂ Back
    definable
  intro b a h
  rcases h with h|⟨rfl,h⟩
  · obtain ⟨small,_,_,row⟩ := h.view
    rcases row with ⟨i,j,u,v,hi,hj,r⟩|⟨i,j,rfl,rfl,r⟩|⟨i,j,k,l,rfl,rfl,r,s⟩|⟨i,p,q,rfl,rfl,r⟩
    · have ne := atom (i := i) (j := j) small (r.imp And.left And.left)
      refine .inl ⟨u,v,i,j,inverseName hi ne.1,inverseName hj ne.2,?_⟩
      exact r.imp (fun z => ⟨z.2,z.1⟩) (fun z => ⟨z.2,z.1⟩)
    · exact .inr (.inl ⟨j,i,rfl,rfl,.inl r⟩)
    · exact .inr (.inr (.inl ⟨k,l,i,j,rfl,rfl,.inl r,.inl s⟩))
    · have sm := smaller (k := 4) small
      refine .inr (.inr (.inr ⟨i,q,p,rfl,rfl,.inr ⟨sm.1,?_⟩⟩))
      rcases r with ⟨_,rfl⟩|⟨_,e⟩
      · exact .inr ⟨rfl,sm.2,Bottom.body h.view.2.1⟩
      · exact .inl e
  · rcases descend h with ⟨i,j,r⟩|⟨i,rfl,r⟩|⟨i,j,rfl,r,s⟩|⟨i,p,rfl,r⟩
    · have ne := atom h.1 r
      exact .inl ⟨i,j,i,j,.inr ⟨ne.1,rfl⟩,.inr ⟨ne.2,rfl⟩,r.imp (fun e => ⟨e,e⟩) (fun e => ⟨e,e⟩)⟩
    · exact .inr (.inl ⟨i,i,rfl,rfl,.inr ⟨rfl,r⟩⟩)
    · exact .inr (.inr (.inl ⟨i,j,i,j,rfl,rfl,.inr ⟨rfl,r⟩,.inr ⟨rfl,s⟩⟩))
    · exact .inr (.inr (.inr ⟨i,p,p,rfl,rfl,.inr ⟨(smaller (k := 4) h.1).1,.inr ⟨rfl,r⟩⟩⟩))

private theorem secondSafe (x t : M) :
    Absence.Permitted t x (fun n => Image x t n ∨ Low t n) := by
  constructor
  · have d := image_def x t
    have f := low_def t
    definable
  intro n h
  rcases h with ⟨a,h⟩|h
  · obtain ⟨small,w,_,row⟩ := h.view
    rcases row with ⟨i,j,u,v,_,_,r⟩|⟨i,j,rfl,rfl,r⟩|⟨i,j,k,l,rfl,rfl,r,s⟩|⟨i,p,q,rfl,rfl,r⟩
    · exact .inl ⟨u,v,r.imp And.right And.right⟩
    · exact .inr (.inl ⟨j,rfl,.inl ⟨i,r⟩⟩)
    · exact .inr (.inr (.inl ⟨k,l,rfl,.inl ⟨i,r⟩,.inl ⟨j,s⟩⟩))
    · refine .inr (.inr (.inr ⟨i,q,rfl,.inr ?_⟩))
      rcases r with ⟨_,rfl⟩|⟨ne,e⟩
      · have s := (smaller (k := 4) small).2
        exact ⟨.inr ⟨s,Bottom.body w⟩,fun _ => Absence.high (Bottom.body w) s⟩
      · exact ⟨.inl ⟨p,e⟩,fun eq => (ne eq).elim⟩
  · rcases descend h with r|⟨i,rfl,r⟩|⟨i,j,rfl,r,s⟩|⟨i,p,rfl,r⟩
    · exact .inl r
    · exact .inr (.inl ⟨i,rfl,.inr r⟩)
    · exact .inr (.inr (.inl ⟨i,j,rfl,.inr r,.inr s⟩))
    · exact .inr (.inr (.inr ⟨i,p,rfl,.inr ⟨.inr r,fun _ => Absence.high r.2 r.1⟩⟩))

private theorem absentName (e : x ≠ t) (h : Change x t i u) : u ≠ x := by
  rcases h with ⟨_,rfl⟩|⟨h,rfl⟩
  · exact e.symm
  · exact h

theorem Shift.free (h : Shift x t a b) (e : x ≠ t) : FreshFor x (allS t b) := by
  refine Absence.noFree (A := fun n => n = allS t b ∨ Image x t n)
    (x := x) ⟨?_,?_⟩ (.inl rfl)
  · have d := image_def x t
    definable
  · intro n hn
    rcases hn with rfl|⟨m,g⟩
    · exact .inr (.inr (.inr ⟨t,b,rfl,.inr (.inr ⟨a,h⟩)⟩))
    rcases g.view.2.2.2 with ⟨i,j,u,v,hi,hj,r⟩|⟨i,j,rfl,rfl,r⟩|
      ⟨i,j,k,l,rfl,rfl,r,s⟩|⟨i,p,q,rfl,rfl,r⟩
    · exact .inl ⟨u,v,r.imp And.right And.right,absentName e hi,absentName e hj⟩
    · exact .inr (.inl ⟨j,rfl,.inr ⟨i,r⟩⟩)
    · exact .inr (.inr (.inl ⟨k,l,rfl,.inr ⟨i,r⟩,.inr ⟨j,s⟩⟩))
    · exact .inr (.inr (.inr ⟨i,q,rfl,r.imp And.left (fun u => .inr ⟨p,u.2⟩)⟩))

theorem Shift.forward (h : Shift x t a b) : Rename x t a b :=
  ⟨(firstSafe x t).safe ⟨h.view.1,h.view.2.1⟩,(Fresh.forward (x := x) (t := t)).run h⟩

theorem Shift.backward (h : Shift x t a b) : Rename t x b a :=
  ⟨(secondSafe x t).safe (.inl ⟨a,h⟩),(reverseGraph x t).run (.inl h)⟩

theorem reversible (x : M) (w : Formed a) (small : lt a t) (e : x ≠ t) :
    ∃ b, Formed b ∧ Rename x t a b ∧ Rename t x b a ∧ FreshFor x (allS t b) := by
  obtain ⟨b,h⟩ := openAt x w small
  exact ⟨b,h.view.2.2.1,h.forward,h.backward,h.free e⟩

theorem Shift.allBinder (h : Shift x t a b) (bound : lt (allS x a) t) :
    Pad.Both (allS x a) (allS t b) := by
  obtain ⟨_,wa,wb,_⟩ := h.view
  exact ⟨(h.forward.specialize wa wb).bindAfter (Absence.high (Syntax.all x wa) bound),
    (h.backward.specialize wb wa).bindAfter (h.free (smaller (k := 4) bound).1)⟩

theorem Shift.exBinder (h : Shift x t a b) (bound : lt (Source.exS x a) t) :
    Pad.Both (Source.exS x a) (Source.exS t b) := by
  have g : lt (allS x (negS a)) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) bound
  exact ((h.neg (smaller (k := 4) g).2).allBinder g).neg

#check Shift.allBinder
#print axioms Shift.allBinder
#check Shift.exBinder
#print axioms Shift.exBinder
#check reversible
#print axioms reversible
end LTF.B.FromTape.Fresh
