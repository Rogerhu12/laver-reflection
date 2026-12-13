import LTF.G.Arena
import LTF.G.ZF

namespace LTF.G
variable {α σ N : Type} {r : α → α → Prop}

namespace Arena
open TwoLevels

private def fullRow : Aux 2 :=
  .ex 0 (.both (.low 0 0) (.all 1 (.bi (.mem 1 0) (.pred 1))))

private theorem fullRow_ok (B : Arena α σ) (n : Nat) (p : σ) (v : Fin 2 → α) :
    holds B.edge B.cut B.test n p v fullRow ↔
      ∃ b, B.cut n b ∧ ∀ x, B.edge x b ↔ B.test p x := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [fullRow,holds,put,h01]

/-- Use a fixed test supported in the first cut, for example the bottom
cell. No container for all its labels at level zero is required. -/
theorem fixedRow (B : Arena α σ) (p : σ) (hp : B.j p = p)
    (supp : ∀ x, B.test p x → B.cut 0 x) :
    Row (B.rel 0) (fun x => B.test p x.val) := by
  have k := B.shift fullRow 0 p (fun _ => B.output 0 p)
  rw [fullRow_ok,fullRow_ok,hp] at k
  have top : ∀ x, B.edge x (B.output 0 p) ↔ B.test p x := fun x =>
    (B.output_iff 0 p x).trans ⟨And.right,fun h => ⟨supp x h,h⟩⟩
  obtain ⟨b,hb,e⟩ := k.mpr ⟨B.output 0 p,B.eligible 0 p,top⟩
  exact ⟨⟨b,hb⟩,fun x => e x.val⟩

end Arena

/-- Named bottom labels with the induction instance for W. -/
structure Bottom (r : α → α → Prop) (N : Type) where
  name : N → α
  zero : N
  succ : N → N
  lt : N → N → Prop
  row : ∀ x n, r x (name n) ↔ ∃ m, lt m n ∧ x = name m
  first : ∀ m, ¬ lt m zero
  step : ∀ m n, lt m (succ n) ↔ lt m n ∨ m = n
  linear : ∀ m n, lt m n ∨ m = n ∨ lt n m
  inductW : (∀ n, (∀ m, lt m n → W r (name m)) → W r (name n)) →
    ∀ n, W r (name n)

namespace Bottom
variable (B : Bottom r N) (L : Level r)

theorem good (n : N) : W r (B.name n) := by
  refine B.inductW ?_ n
  intro a ih
  apply W.up
  intro x e
  obtain ⟨m,d,rfl⟩ := (B.row x a).mp e
  exact ih m d

def num (n : N) := L.cls (B.name n) (B.good n)

theorem members (n : N) (X : L.World) :
    L.mem X (B.num L n) ↔ ∃ m, B.lt m n ∧ B.num L m = X := by
  constructor
  · intro h
    obtain ⟨x,hx,e,rfl⟩ := L.mem_cls.mp h
    obtain ⟨m,d,rfl⟩ := (B.row x n).mp e
    exact ⟨m,d,rfl⟩
  · rintro ⟨m,d,rfl⟩
    exact L.edge ((B.row _ n).mpr ⟨m,d,rfl⟩)

theorem zeroRow : EmptyAt L.mem (B.num L B.zero) := by
  intro X h
  obtain ⟨m,d,_⟩ := (B.members L B.zero X).mp h
  exact B.first m d

theorem successor (n : N) : Next L.mem (B.num L n) (B.num L (B.succ n)) := by
  intro X
  rw [B.members L,B.members L]
  constructor
  · rintro ⟨m,e,rfl⟩
    rcases (B.step m n).mp e with p | p
    · exact .inl ⟨m,p,rfl⟩
    · exact .inr (congrArg (B.num L) p)
  · rintro (⟨m,p,rfl⟩ | rfl)
    · exact ⟨m,(B.step m n).mpr (.inl p),rfl⟩
    · exact ⟨n,(B.step n n).mpr (.inr rfl),rfl⟩

theorem inside (ω : L.World) (hw : InductiveSet L.mem ω)
    (induct : L.mem (B.num L B.zero) ω →
      (∀ x, L.mem (B.num L x) ω → L.mem (B.num L (B.succ x)) ω) →
        ∀ x, L.mem (B.num L x) ω) :
    ∀ x, L.mem (B.num L x) ω := by
  apply induct
  · obtain ⟨z,hz,e⟩ := hw.1
    have eq : z = B.num L B.zero := L.extensional (fun t =>
      ⟨fun p => False.elim (e t p), fun p => False.elim (B.zeroRow L t p)⟩)
    exact eq ▸ hz
  · intro x hx
    obtain ⟨s,hs,e⟩ := hw.2 _ hx
    have eq : s = B.num L (B.succ x) := L.extensional (fun t =>
      (e t).trans (B.successor L x t).symm)
    exact eq ▸ hs

theorem strictOrder (cut : ∀ n, Slice r (fun u => Sim r u (B.name n))) (m n : N) :
    L.mem (B.num L m) (B.num L n) ↔ B.lt m n := by
  have irr (x : N) : ¬ L.mem (B.num L x) (B.num L x) := by
    intro d
    obtain ⟨v,p,h⟩ := L.minimum (cut x) (B.good x) (L.refl _)
    obtain ⟨z,hz,f,c⟩ := L.mem_cls.mp d
    obtain ⟨y,g,k⟩ := p.matching.2 z f
    change L.cls z hz = L.cls (B.name x) (B.good x) at c
    exact h y g (L.trans k (L.eq_cls.mp c))
  have inj (a b : N) (e : B.num L a = B.num L b) : a = b := by
    rcases B.linear a b with h | h | h
    · have d := (B.members L b (B.num L a)).mpr ⟨a,h,rfl⟩
      exact False.elim (irr b (e ▸ d))
    · exact h
    · have d := (B.members L a (B.num L b)).mpr ⟨b,h,rfl⟩
      exact False.elim (irr a (e.symm ▸ d))
  constructor
  · intro e
    obtain ⟨x,d,p⟩ := (B.members L n _).mp e
    exact inj x m p ▸ d
  · exact fun d => (B.members L n _).mpr ⟨m,d,rfl⟩

theorem codedRange (allNames : Row r (fun x => ∃ m, B.name m = x)) :
    Row L.mem (fun Z => ∃ m, B.num L m = Z) := by
  obtain ⟨b,d⟩ := allNames
  have wb : W r b := by
    apply W.up
    intro x h
    obtain ⟨m,rfl⟩ := (d x).mp h
    exact B.good m
  refine ⟨L.cls b wb,fun Z => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨x,hx,h,rfl⟩ := L.mem_cls.mp e
    obtain ⟨m,rfl⟩ := (d x).mp h
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact L.edge ((d _).mpr ⟨m,rfl⟩)

/-- The result has the membership type of the downstream natural-number
interface, with U the whole quotient and M the subtype of naturals. -/
theorem exactRow (allNames : Row r (fun x => ∃ m, B.name m = x))
    (ω : L.World) (inside : ∀ m, L.mem (B.num L m) ω) :
    ∃ row : L.World, ∀ y : {Z // L.mem Z ω},
      L.mem y.val row ↔ ∃ x, (⟨B.num L x,inside x⟩ : {Z // L.mem Z ω}) = y := by
  obtain ⟨t,d⟩ := B.codedRange L allNames
  refine ⟨t,fun y => (d y.val).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,e⟩
    exact ⟨x,Subtype.ext e⟩
  · rintro ⟨x,e⟩
    exact ⟨x,congrArg Subtype.val e⟩

end Bottom

theorem Arena.bottomRow (A : Arena α σ) (L : Level (A.rel 0))
    (B : Bottom (A.rel 0) N) (p : σ) (hp : A.j p = p)
    (supp : ∀ x, A.test p x → A.cut 0 x)
    (names : ∀ x : A.Tag 0, A.test p x.val ↔ ∃ n, B.name n = x)
    (ω : L.World) (inside : ∀ m, L.mem (B.num L m) ω) :
    ∃ row : L.World, ∀ y : {Z // L.mem Z ω},
      L.mem y.val row ↔ ∃ x, (⟨B.num L x,inside x⟩ : {Z // L.mem Z ω}) = y := by
  obtain ⟨a,h⟩ := A.fixedRow p hp supp
  exact B.exactRow L ⟨a,fun v => (h v).trans (names v)⟩ ω inside

#check Arena.bottomRow
#print axioms Arena.bottomRow
#print axioms Bottom.strictOrder
#check Arena.fixedRow
#check Bottom.exactRow
#print axioms Arena.fixedRow
#print axioms Bottom.successor
#print axioms Bottom.exactRow
end LTF.G
