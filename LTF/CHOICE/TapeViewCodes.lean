import LTF.CHOICE.Scope
import LTF.CHOICE.TapeView

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node)
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Z} {j : Y → Z} {h : X → Y} {ω a b e : Z} {V : X}

namespace View
variable (d : View r s t i j h ω a b e V)
include d

theorem slots {n : Z} (hn : t n ω) : ∀ z, t z n → Fixed i j h z := by
  have nat := (d.nums _).mp hn
  intro z m
  apply d.number
  apply (TOP3.Critical.natural _).mpr
  intro u zero next
  obtain ⟨q,row⟩ := d.base.sep (fun v => ∀ y, t y v → t y u)
    (Henkin.ZFData.subPure .root (.param u)) u
  have start (x : Z) (e : ∀ y, ¬ t y x) : t x q :=
    (row x).mpr ⟨zero x e,fun y l => (e y l).elim⟩
  have step (x : Z) (m : t x q) (y : Z) (b : B.IsSucc t x y) : t y q := by
    obtain ⟨xs,k⟩ := (row _).mp m
    exact (row _).mpr ⟨next _ xs _ b,fun v l => ((b v).mp l).elim (k v) (fun a => a.symm ▸ xs)⟩
  exact ((row n).mp ((TOP3.Critical.natural _).mp nat q start step)).2 z m

theorem codes {n F : Z} (hn : t n ω) (g : Language t n F) :
    ∀ p, t p F → Fixed i j h p := by
  have low := g.2 (i V) (d.src.generated ((d.nums _).mp hn))
  have slot := d.slots hn
  obtain ⟨q,row⟩ := d.base.sep (fun p => Reads t e p p)
    (TypedPure.reads (.param e) .root .root) F
  have cut : Row t (fun p => t p F ∧ Fixed i j h p) := by
    refine ⟨q,fun p => (row p).trans (and_congr_right ?_)⟩
    intro m
    obtain ⟨v,l,rfl⟩ := (initialTrace d.I _ _).mp (low p m)
    constructor
    · intro hit u eq
      rw [d.I.inject _ _ eq]
      exact single d.map (d.act v l) hit
    intro fix
    have u := d.act v l
    rwa [fix v rfl] at u
  apply g.induct cut
  · rintro u v p m b (z|z)
    · exact d.fixedNode (slot u m) (slot v b) z
    exact d.fixedNode (slot u m) (slot v b) z
  · exact fun _ _ _ q w => d.fixedTag q w
  · exact fun _ _ _ _ _ q v w => d.fixedNode q v w
  exact fun u _ _ m _ q w => d.fixedNode (slot u m) q w

theorem alphabet {n F : X} (hn : t (i n) ω) (g : Language t (i n) (i F)) :
    j (h F) = i F := by
  have small := d.src.generated ((d.nums _).mp hn)
  have sub : t (i V) (j (h V)) := by
    rw [d.source,d.target]
    exact d.base.stageStep d.high
  obtain ⟨K,eq⟩ := d.J.down _ _ (g.inStage small d.tgt sub)
  have moved := (Shift.language d.lift n F).mp (downLanguage d.I d.left d.base g)
  have other : Language s (h n) K := by
    apply downLanguage d.J d.right d.base
    rwa [eq,d.fix n hn]
  have same := d.right.ext (h F) K (moved.same other)
  rw [same,eq]

#print axioms codes
end View
end LTF.CHOICE.Through
