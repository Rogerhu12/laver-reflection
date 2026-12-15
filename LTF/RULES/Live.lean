import LTF.H6.Coherence
import LTF.H6.FreeInterpretation
import LTF.H6.Persistence

/-! Fixed finite leaf information with original mask extensions at
every source challenge. No new logical constraint is imposed. -/
namespace LTF.RULES.Stable
open Laver.Arith LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {p s u v a d c e : M}

def Live (D : M → Prop) (W : Choice.Choices M) (p s : M) :=
  ∀ b, ∃ u v, Free.Mask D W b u v ∧ Free.Includes p s u v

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
  obtain ⟨x,y,mask,l,r⟩ := Free.merge mh mg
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

theorem Live.separate (h : Live D W p s) (yes : mark p c e) (no : mark s c e) : False := by
  obtain ⟨u,v,mask,inc⟩ := h (num 0)
  exact Free.separate mask c e (inc.1 c e yes) (inc.2 c e no)

theorem Live.complete (h : Live D W p s) (cut e : M) :
    ∃ t, Free.Compatible p s cut e t := by
  obtain ⟨u,v,mask,inc⟩ := h (num 0)
  obtain ⟨t,compatible⟩ := Free.complete mask cut e
  exact ⟨t,compatible.pull inc⟩

theorem Live.positive (h : Live D W p s) (forced : Free.Forces p s c e True) :
    Free.Positive D W c e := by
  intro b
  obtain ⟨u,v,mask,inc⟩ := h b
  exact ⟨u,v,mask,forced.mono inc⟩

theorem Live.negative (h : Live D W p s) (forced : Free.Forces p s c e False) :
    Free.Negative D W c e := by
  intro b
  obtain ⟨u,v,mask,inc⟩ := h b
  exact ⟨u,v,mask,forced.mono inc⟩

variable {n : Nat}
def includesF (p s u v : Term n) : Form n :=
  .all (.all (.and
    (.imp (Choice.bitF p.lift.lift (.var 1) (.var 0))
      (Choice.bitF u.lift.lift (.var 1) (.var 0)))
    (.imp (Choice.bitF s.lift.lift (.var 1) (.var 0))
      (Choice.bitF v.lift.lift (.var 1) (.var 0)))))

theorem satIncludes (ρ : Fin n → M) (p s u v : Term n) :
    sat ρ (includesF p s u v) ↔
      Free.Includes (val ρ p) (val ρ s) (val ρ u) (val ρ v) := by
  simp only [includesF,sat_and,sat,Choice.sat_bitF,val_lift,val]
  constructor
  · intro h
    exact ⟨fun c e hit => (h c e).1 hit,fun c e hit => (h c e).2 hit⟩
  · rintro ⟨hp,hs⟩ c e
    exact ⟨hp c e,hs c e⟩

def liveF (w : Form 4) (h p s : Term n) : Form n :=
  .all (.ex (.ex (.and
    (Free.maskF w h.lift.lift.lift (.var 2) (.var 1) (.var 0))
    (includesF p.lift.lift.lift s.lift.lift.lift (.var 1) (.var 0)))))

theorem satLive (ρ : Fin n → M) (w : Form 4) (h p s : Term n) :
    sat ρ (liveF w h p s) ↔
      Live (Tower.names (val ρ h)) (Choice.chart w) (val ρ p) (val ρ s) := by
  simp only [liveF,sat,sat_ex,sat_and,Free.sat_mask,satIncludes,val_lift,val,Live] <;> rfl

#print axioms Live.merge
#print axioms Live.complete
#print axioms satLive
end LTF.RULES.Stable
