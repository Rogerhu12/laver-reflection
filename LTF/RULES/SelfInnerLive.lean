import LTF.RULES.SelfInnerMerge
import LTF.RULES.Live

/-! Persistent supports for the corrected masks. Separation is not
assumed: it will be proved at admissible assignments by source-code
induction. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {p s u v a d c e : M}

theorem Live.mono (h : Live D W p s) (keep : Free.Includes a d p s) :
    Live D W a d := by
  intro b
  obtain ⟨u,v,mask,inc⟩ := h b
  exact ⟨u,v,mask,⟨fun c e hit => inc.1 c e (keep.1 c e hit),
    fun c e hit => inc.2 c e (keep.2 c e hit)⟩⟩

theorem Live.merge (h : Live D W p s) (g : Live D W u v) :
    ∃ a d, Live D W a d ∧ Free.Includes p s a d ∧ Free.Includes u v a d := by
  obtain ⟨a,ha⟩ := Join.combine p u
  obtain ⟨d,hd⟩ := Join.combine s v
  have left : Free.Includes p s a d :=
    ⟨fun c e hit => (ha c e).mpr (.inl hit),
      fun c e hit => (hd c e).mpr (.inl hit)⟩
  have right : Free.Includes u v a d :=
    ⟨fun c e hit => (ha c e).mpr (.inr hit),
      fun c e hit => (hd c e).mpr (.inr hit)⟩
  refine ⟨a,d,?_,left,right⟩
  intro b
  obtain ⟨p',s',mh,ih⟩ := h b
  obtain ⟨u',v',mg,ig⟩ := g b
  obtain ⟨x,y,mask,l,r,_,_⟩ := _root_.LTF.RULES.SelfInner.merge mh mg
  refine ⟨x,y,mask,?_,?_⟩
  · intro c e hit
    exact ((ha c e).mp hit).elim
      (fun z => l.1 c e (ih.1 c e z)) (fun z => r.1 c e (ig.1 c e z))
  · intro c e hit
    exact ((hd c e).mp hit).elim
      (fun z => l.2 c e (ih.2 c e z)) (fun z => r.2 c e (ig.2 c e z))

theorem Live.empty : Live D W (num 0 : M) (num 0) := by
  intro b
  refine ⟨num 0,num 0,?_,⟨fun _ _ h => h,fun _ _ h => h⟩⟩
  intro c e hit
  exact hit.elim (fun h => (not_lt_zero _ (Names.bit_lt h)).elim)
    (fun h => (not_lt_zero _ (Names.bit_lt h)).elim)

theorem Live.leaf (h : Live D W p s) (hit : mark p c e ∨ mark s c e) : Free.Leaf c := by
  obtain ⟨u,v,mask,inc⟩ := h (num 0)
  exact mask.leaf c e (hit.imp (inc.1 c e) (inc.2 c e))

theorem Live.positive (h : Live D W p s) (forced : Forces p s c e True) :
    Positive D W c e := by
  intro b
  obtain ⟨u,v,mask,inc⟩ := h b
  exact ⟨u,v,mask,forced.mono inc⟩

theorem Live.negative (h : Live D W p s) (forced : Forces p s c e False) :
    Negative D W c e := by
  intro b
  obtain ⟨u,v,mask,inc⟩ := h b
  exact ⟨u,v,mask,forced.mono inc⟩


theorem fromLive (source : Stable.Live D W p s) : Live D W p s := by
  intro b
  obtain ⟨u,v,mask,keep⟩ := source b
  exact ⟨u,v,fromMask mask,keep⟩

#print axioms Live.merge
#print axioms Live.positive
#print axioms fromLive
end LTF.RULES.SelfInner
