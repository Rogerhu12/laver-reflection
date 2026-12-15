import LTF.CHOICE.Scope
import LTF.CHOICE.CodeDC
import LTF.CHOICE.TapeColumns

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {i j k : Nat}

def Value (r : X → X → Prop) (b y : X) :=
  ∃ c A, Next r b c ∧ RankStage r c A ∧ r y A

def Columns (r : X → X → Prop) (d δ L : X) :=
  ∀ b, r b δ → ∀ i u, r i d → OP r i b u → ∀ y,
    Reads r L u y ↔ Value r b y

theorem Coded.value : Coded (fun r a => Value r (a i) (a j)) := by
  unfold Value
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.next (Coded.both Coded.rankStage Coded.mem)

theorem Coded.columns : Coded (fun r a => Columns r (a i) (a j) (a k)) := by
  unfold Columns
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.imp Coded.op
  apply Coded.all
  exact Coded.iff' Coded.reads Coded.value

theorem Coded.product : Coded (fun r a => Collapse.Product r (a i) (a j) (a k)) := by
  unfold Collapse.Product
  code_logic

variable (B : Base r) {δ b d L K : X}

include B

theorem valueIff (h : Ordinal r b) (y : X) :
    Value r b y ↔ r y (B.stage (B.succ b)) := by
  constructor
  · rintro ⟨c,A,t,q,m⟩
    have e := B.ext c _ fun z => (t z).trans (B.next b z).symm
    subst c
    rwa [B.stageEq (B.succOrd h) q] at m
  exact fun m => ⟨_,_,B.next b,B.stageAt (B.succOrd h),m⟩

theorem columnsIff (h : Ordinal r δ) : Columns r d δ L ↔ Collapse.ColumnValues B d δ L := by
  constructor
  · intro g b m i u n e y
    exact (g b m i u n e y).trans (valueIff B (h.down m) y)
  intro g b m i u n e y
  exact (g b m i u n e y).trans (valueIff B (h.down m) y).symm

theorem columnsExist (h : Ordinal r δ) (p : Collapse.Product r d δ K) :
    ∃ L, Columns r d δ L := by
  let R := fun u y => ∃ i b, r i d ∧ r b δ ∧ OP r i b u ∧ Value r b y
  have dp : Collapse.Formula r R := by
    intro Γ instScope u y hu hy
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.both (.mem (.wk .top) (.param d))
    apply TypedPure.both (.mem .top (.param δ))
    apply TypedPure.both (TypedPure.op (.wk .top) .top (.wk (.wk hu)))
    let a := fun z : X × X × Γ => push (fun _ => y z.2.2) z.1
    exact (Coded.value (i := 0) (j := 1)).pure a (by
      rintro (_|n)
      · exact .top
      exact .wk (.wk hy))
  obtain ⟨L,_,t⟩ := B.toSets.pack dp K (B.stage δ)
  refine ⟨L,?_⟩
  intro b m i u n e y
  rw [t]
  constructor
  · rintro ⟨_,_,a,c,_,_,g,k⟩
    obtain ⟨rfl,rfl⟩ := op_unique e g
    exact k
  intro v
  have sub : Sub r (B.succ b) δ := by
    intro z q
    rcases (B.next b z).mp q with s|rfl
    · exact h.1 _ m _ s
    exact m
  have bound : r y (B.stage δ) := by
    have my := (valueIff B (h.down m) y).mp v
    rcases B.ordLe (B.succOrd (h.down m)) h sub with a|a
    · rwa [a] at my
    exact B.stageMono h a y my
  exact ⟨(p _).mpr ⟨i,b,n,m,e⟩,bound,i,b,n,m,e,v⟩

#print axioms columnsExist
end LTF.CHOICE.Syntax
