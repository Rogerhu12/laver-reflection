import LTF.TOP3.FullTerminal

/-! Pick the universe, assignment and table before reading a line.
The chosen trial, initial assignment and output code are then kept
throughout the alternative for a selected host. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}

open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

theorem fullChecked (c : Chain T h H l X) (pos : lt (num 1) h)
    (hi : lt d H) (len : le (S d) l)
    (none : ¬ (High.Contains d .union ∨ High.Contains d .power)) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : Tri M, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s, ∃ x v : M,
      (allSlots g p d).ok (c.series.col (num 0) (num 0)) x ∧
      (∀ i, lt i d → Env.At d b x i (Names.beta (num 0))) ∧
      Certified c g p v d ∧ Legal c g p v hi ∧
      ∀ q, Checked d q → Defect c.series (allSlots g p d) d v ∨
        Reached c.series (allSlots g p d) v q x := by
  have start := lt_trans zero_lt_one pos
  obtain ⟨b,P,raw,rank,p,g⟩ := LayerCode.build T start s
  have f := c.series.front (num 0) (zero_le _)
  have base : Names.Ok s (c.series.col (num 0) (num 0)) (Names.beta (num 0)) :=
    ⟨f.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le start f.start)⟩
  obtain ⟨x,ok,init⟩ := Env.seed (finite g p) d (oldPresent g p base)
  obtain ⟨v,tbl,logic⟩ := written c g p hi
  refine ⟨b,P,raw,rank,p,g,x,v,ok,init,tbl,logic,?_⟩
  intro q proof
  rcases fullTerminal tbl logic pos none proof len with bad|good
  · exact .inl bad
  exact .inr (good x ok)

theorem fullSelected (σ : Fin 8 → M) (sel : SatCtx σ H6.Pieces.selected) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = σ 3 ∧ η 32 = σ 4 ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (σ 4)) (η 29) (η 20),
    ∃ hi : lt (σ 5) (η 27),
    ∃ b : M, ∃ P : Slots (actual η ok) (S (η 21)) M,
    ∃ raw : Tri M, ∃ rank : M → M, ∃ p : Env.Finite P b,
    ∃ g : Graded P raw rank (η 26), ∃ x v : M,
      let L := c.toChain.series
      let U := allSlots g p (σ 5)
      U.ok (L.col (num 0) (num 0)) x ∧
      (∀ i, lt i (σ 5) → Env.At (σ 5) b x i (Names.beta (num 0))) ∧
      Certified c.toChain g p v (σ 5) ∧ Legal c.toChain g p v hi ∧
      ∃ q, High.Source (σ 7) (σ 6) q ∧ Checked (σ 5) q ∧
        (Defect L U (σ 5) v ∨ Reached L U v q x) := by
  obtain ⟨η,ok,trial,count,high,c⟩ := original sel
  have size := hostLength _ sel
  have hi := lt_of_le_of_lt size high
  obtain ⟨b,P,raw,rank,p,g,x,v,start,init,tbl,logic,all⟩ :=
    fullChecked c.toChain (baseHigh _ ok) hi (Wire.succMono size) (High.excludesLiterals σ sel)
  obtain ⟨q,src,proof⟩ := selectedSource _ sel
  exact ⟨η,ok,trial,count,c,hi,b,P,raw,rank,p,g,x,v,start,init,tbl,logic,q,src,proof,all q proof⟩

#print axioms fullChecked
#print axioms fullSelected
end LTF.TOP3.Command.Heredity.Expiry