import LTF.TOP2.LanguageLocalCore

/-!
# The least language from closure on bounded pieces

For each prospective code p, test every transitive A in W containing p.
A row U in W must contain p if it is closed under all constructor
instances whose output lies in A. Quantifiers in this test range only
over members of W.

For leastness against an arbitrary ambient generated set G, use the
earlier stage A from RankBound.common and test U = A ∩ G. Two applications
of the stage difference test produce U and the stage rule places U in W.
The width n can be any object satisfying the original internal InOmega.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Pair InOmega u u₂ fresh)
open LTF.B.EmbeddingFormula (transitive)
open LTF.H6.Atomic (Tagged Node)
open LTF.H6.Rank (SubsetOf)
open Table (Clause)
variable {α : Type} {r : α → α → Prop} {W n A U p x y : α} {m k : Nat}

namespace Least

def ClosedOn (r : α → α → Prop) (n A U : α) :=
  ∀ p, r p A → Clause.Each (fun c => c.Valid r n U p → r p U)

def Forced (r : α → α → Prop) (n p : α) :=
  ∀ A, G.Closed r A → r p A → ∀ U, ClosedOn r n A U → r p U

private def closedCode (n A U : Fin m) :
    Describes m (fun _ r v => ClosedOn r (v n) (v A) (v U)) := by
  unfold ClosedOn
  apply Describes.all
  apply Describes.imp
  · exact .mem (fresh m) (u A)
  apply CutSyntax.each
  intro j ρ c
  exact .imp (CutSyntax.valid c (ρ (u n)) (ρ (u U)) (ρ (fresh m)))
    (.mem (ρ (fresh m)) (ρ (u U)))

private def closed (A : Fin m) : Describes m (fun _ r v => G.Closed r (v A)) :=
  ⟨transitive A,fun _ _ _ => holds_transitive A⟩

private def forcedCode (n p : Fin m) :
    Describes m (fun _ r v => Forced r (v n) (v p)) := by
  unfold Forced
  apply Describes.all
  apply Describes.imp
  · exact closed (fresh m)
  apply Describes.imp
  · exact .mem (u p) (fresh m)
  apply Describes.all
  exact .imp (closedCode (u₂ n) (u (fresh m)) (fresh (m+1)))
    (.mem (u₂ p) (fresh (m+1)))

private theorem tagBelow (tr : G.Closed r A) (hp : r p A) (h : Tagged r k p x) :
    r x A := by
  obtain ⟨_,_,pair⟩ := h
  exact (Transitive.components tr hp pair).2

private theorem nodeBelow (tr : G.Closed r A) (hp : r p A) (h : Node r k p x y) :
    r x A ∧ r y A := by
  obtain ⟨_,pair,tag⟩ := h
  exact Transitive.components tr (tagBelow tr hp tag) pair

private theorem below {c : Clause α} (tr : G.Closed r A) (hp : r p A)
    (v : c.Valid r n W p) (u : c.Uses x) : r x A := by
  cases c with
  | equal _ _ => exact False.elim u
  | member _ _ => exact False.elim u
  | neg a => exact (show x = a from u).symm ▸ tagBelow tr hp v.2
  | imp a b =>
    rcases (show x = a ∨ x = b from u) with rfl|rfl
    · exact (nodeBelow tr hp v.2.2).1
    · exact (nodeBelow tr hp v.2.2).2
  | all _ a => exact (show x = a from u).symm ▸ (nodeBelow tr hp v.2.2).2

private theorem rebase {c : Clause α} (v : c.Valid r n W p)
    (children : ∀ x, c.Uses x → r x U) : c.Valid r n U p := by
  cases c with
  | equal _ _ => exact v
  | member _ _ => exact v
  | neg a => exact ⟨children a rfl,v.2⟩
  | imp a b => exact ⟨children a (Or.inl rfl),children b (Or.inr rfl),v.2.2⟩
  | all _ a => exact ⟨v.1,children a rfl,v.2.2⟩

/-- Forget the proof of membership in W at each slot of a clause. -/
def ambient : Clause (Point r W) → Clause α
  | .equal i j => .equal i.val j.val
  | .member i j => .member i.val j.val
  | .neg a => .neg a.val
  | .imp a b => .imp a.val b.val
  | .all i a => .all i.val a.val

section
variable (cl : G.Closed r W)
include cl

theorem toPointsOn (n U p : Point r W) {c : Clause α} (v : c.Valid r n.val U.val p.val) :
    ∃ b : Clause (Point r W), ambient b = c ∧ b.Valid (Inside r W) n U p := by
  have atN (i : α) (hi : r i n.val) : r i W := cl _ n.property i hi
  have atU (a : α) (ha : r a U.val) : r a W := cl _ U.property a ha
  cases c with
  | equal i j =>
    let a : Point r W := ⟨i,atN i v.1⟩
    let b : Point r W := ⟨j,atN j v.2.1⟩
    exact ⟨.equal a b,rfl,v.1,v.2.1,(Transitive.inside_node cl 0 p a b).mpr v.2.2⟩
  | member i j =>
    let a : Point r W := ⟨i,atN i v.1⟩
    let b : Point r W := ⟨j,atN j v.2.1⟩
    exact ⟨.member a b,rfl,v.1,v.2.1,(Transitive.inside_node cl 1 p a b).mpr v.2.2⟩
  | neg a =>
    let x : Point r W := ⟨a,atU a v.1⟩
    exact ⟨.neg x,rfl,v.1,(Transitive.inside_tag cl 2 p x).mpr v.2⟩
  | imp a b =>
    let x : Point r W := ⟨a,atU a v.1⟩
    let y : Point r W := ⟨b,atU b v.2.1⟩
    exact ⟨.imp x y,rfl,v.1,v.2.1,(Transitive.inside_node cl 3 p x y).mpr v.2.2⟩
  | all i a =>
    let j : Point r W := ⟨i,atN i v.1⟩
    let x : Point r W := ⟨a,atU a v.2.1⟩
    exact ⟨.all j x,rfl,v.1,v.2.1,(Transitive.inside_node cl 4 p j x).mpr v.2.2⟩

theorem fromPointsOn {n U p : Point r W} {c : Clause (Point r W)}
    (v : c.Valid (Inside r W) n U p) :
    (ambient c).Valid r n.val U.val p.val := by
  cases c with
  | equal i j => exact ⟨v.1,v.2.1,(Transitive.inside_node cl 0 p i j).mp v.2.2⟩
  | member i j => exact ⟨v.1,v.2.1,(Transitive.inside_node cl 1 p i j).mp v.2.2⟩
  | neg a => exact ⟨v.1,(Transitive.inside_tag cl 2 p a).mp v.2⟩
  | imp a b => exact ⟨v.1,v.2.1,(Transitive.inside_node cl 3 p a b).mp v.2.2⟩
  | all i a => exact ⟨v.1,v.2.1,(Transitive.inside_node cl 4 p i a).mp v.2.2⟩

end

variable (d : Data r W)
include d

theorem toPoints (n U p : Point r W) {c : Clause α} (v : c.Valid r n.val U.val p.val) :
    ∃ b : Clause (Point r W), ambient b = c ∧ b.Valid (Inside r W) n U p :=
  toPointsOn d.rank.closed n U p v

theorem fromPoints {n U p : Point r W} {c : Clause (Point r W)}
    (v : c.Valid (Inside r W) n U p) :
    (ambient c).Valid r n.val U.val p.val :=
  fromPointsOn d.rank.closed v

private theorem closedOnInside (n A U : Point r W) :
    ClosedOn (Inside r W) n A U ↔ ClosedOn r n.val A.val U.val := by
  constructor
  · intro h p hp
    let z : Point r W := ⟨p,d.rank.closed _ A.property _ hp⟩
    apply Clause.each_iff.mpr
    intro c v
    obtain ⟨b,_,t⟩ := toPoints d n U z v
    exact Clause.each_iff.mp (h z hp) b t
  · intro h p hp
    apply Clause.each_iff.mpr
    intro c v
    exact Clause.each_iff.mp (h p.val hp) (ambient c) (fromPoints d v)

def Necessary (r : α → α → Prop) (W n p : α) :=
  ∀ A, r A W → G.Closed r A → r p A → ∀ U, r U W → ClosedOn r n A U → r p U

private theorem inside (n p : Point r W) :
    Forced (Inside r W) n p ↔ Necessary r W n.val p.val := by
  constructor
  · intro h A ha tr hp U hu ok
    have inner : G.Closed (Inside r W) ⟨A,ha⟩ := fun x hx y hy => tr x.val hx y.val hy
    exact h ⟨A,ha⟩ inner hp ⟨U,hu⟩ ((closedOnInside d n ⟨A,ha⟩ ⟨U,hu⟩).mpr ok)
  · intro h A tr hp U ok
    have outer : G.Closed r A.val := by
      intro x hx y hy
      have hw := d.rank.closed _ A.property x hx
      exact tr ⟨x,hw⟩ hx ⟨y,d.rank.closed x hw y hy⟩ hy
    exact h A.val A.property outer hp U.val U.property ((closedOnInside d n A U).mp ok)

private theorem least {F : α} (gen : Generated r n F)
    (hp : r p W) (need : Necessary r W n p) : r p F := by
  obtain ⟨A,ha,tr,pa,_,put⟩ := d.rank.common p p hp hp
  obtain ⟨D,diff⟩ := d.diff A F
  obtain ⟨U,row⟩ := d.diff A D
  have meet (x : α) : r x U ↔ r x A ∧ r x F := by
    constructor
    · intro h
      obtain ⟨a,b⟩ := (row x).mp h
      exact ⟨a,Classical.byContradiction (fun miss => b ((diff x).mpr ⟨a,miss⟩))⟩
    · exact fun h => (row x).mpr ⟨h.1,fun e => ((diff x).mp e).2 h.2⟩
  have hu := put U (fun x h => ((meet x).mp h).1)
  refine ((meet p).mp (need A ha tr pa U hu ?_)).2
  intro q hq
  apply Clause.each_iff.mpr
  intro c v
  exact (meet q).mpr ⟨hq,(rebase (U := F) v (fun x h => ((meet x).mp (v.child h)).2)).parent gen⟩

variable (localRows : LocalRows r W)
include localRows

omit d in
theorem described {P : Predicate m} (test : Describes m P) (θ : Nat → Point r W) :
    ∃ F, SubsetOf r F W ∧ ∀ z : Point r W,
      r z.val F ↔ P (Point r W) (Inside r W) (fun i => B.Fm.setAt θ 0 z i) := by
  obtain ⟨F,sub,row⟩ := localRows.row test.code θ
  exact ⟨F,sub,fun z => (row z).trans (test.eval _ _ (B.Fm.setAt θ 0 z))⟩

private theorem candidate (hn : r n W) :
    ∃ F, SubsetOf r F W ∧ ∀ p, r p W → (r p F ↔ Necessary r W n p) := by
  let i : Point r W := ⟨n,hn⟩
  have q := described localRows (forcedCode (m := 2) 1 0) (fun _ => i)
  obtain ⟨F,sub,row⟩ := q
  refine ⟨F,sub,fun p hp => ?_⟩
  let z : Point r W := ⟨p,hp⟩
  have atZ : r p F ↔ Forced (Inside r W) i z := row z
  exact atZ.trans (inside d i z)

end Least

open Least

/-- The language is closed under every constructor and is contained
in every ambient generated set, including those outside W. -/
theorem Data.languageOfLocal (d : Data r W) (localRows : LocalRows r W)
    (hn : InOmega r n) : ∃ F, Language r n F := by
  obtain ⟨F,sub,row⟩ := candidate d localRows (d.rank.natural hn)
  refine ⟨F,Table.generatedFrom (r := r) (n := n) (F := W) (D := F) sub ?_,?_⟩
  · intro p c v children
    apply (row p (v.parent (d.rank.generated hn))).mpr
    intro A ha tr pa U hu ok
    apply Clause.each_iff.mp (ok p pa) c
    apply rebase v
    intro x u
    have xf := children x u
    exact (row x (sub x xf)).mp xf A ha tr (below tr pa v u) U hu ok
  · intro G gen p h
    exact least d gen (sub p h) ((row p (sub p h)).mp h)

theorem Data.language (d : Data r W)
    (step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form)
    (hn : InOmega r n) : ∃ F, Language r n F :=
  d.languageOfLocal (d.localRow step) hn

#print axioms Data.languageOfLocal
#print axioms Data.language
end LTF.TOP2.RangeCut
