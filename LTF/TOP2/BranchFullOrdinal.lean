import LTF.TOP2.BranchFullBlocks

/-!
# Transitivity and comparison with unrestricted quantifiers

The two universal edits range over the entire graded universe.
The antecedent signs are obtained after movement. Only then are
the two variables read as representatives of old ordinals.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Blocks
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord before comparable mem_ord)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r x y z a e f m q : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def closedC (i j k : M) :=
  quant j (quant k (arrow (holds j i) (arrow (holds k j) (holds k i))))

def hereditaryC (i j k r : M) := quant j (arrow (holds j i) (closedC j k r))

def triC (j k : M) := disj (equal j k) (disj (holds j k) (holds k j))

def lineC (i j k : M) :=
  quant j (quant k (arrow (holds j i) (arrow (holds k i) (triC j k))))

def ordinalC (i j k r : M) :=
  conj (conj (closedC i j k) (hereditaryC i j k r)) (lineC i j k)

section
variable (logic : Legal c g p v hi)
include logic

private theorem twoTests {cost : Nat}
    (lo : lt (quant j (quant k (arrow a (arrow e f)))) d)
    (ij : i ≠ j) (ik : i ≠ k) (small : lt x h) (known : Reads w i x y)
    (path : Point.Step (num (cost+4)) w o)
    (rule : ∀ {u z : Assign c g p d}, Point.Step (num cost) u z →
      Reads u i x y → (verdict c g p v hi a).pos u → (verdict c g p v hi e).pos u →
      (verdict c g p v hi f).pos z) :
    (verdict c g p v hi (quant j (quant k (arrow a (arrow e f))))).pos o := by
  let D := watch c g p d i y small
  apply logic.allYes (k := cost+3) (D := D) lo path known
  intro w₁ u₁ o₁ time t change
  apply logic.allYes (k := cost+2) (D := D) (subLow lo) time
    ((show Reads w₁ i x y from t).edit change ij)
  intro w₂ u₂ o₂ path₂ q edit
  have l := subLow (subLow lo)
  rw [numeral (cost+1)] at path₂
  apply (logic.imp l).abstracted (P := D) _ path₂
    ((show Reads w₂ i x y from q).edit edit ik)
  intro w₃ u₃ path₃ p₃
  refine (verdict c g p v hi (arrow e f)).reject.clash ?_
    ((verdict c g p v hi (arrow e f)).neg.stable path₃ p₃.2.2)
  rw [numeral cost] at path₃
  apply (logic.imp (argR l)).abstracted (P := D.both (verdict c g p v hi a).pos)
    _ path₃ ⟨p₃.1,p₃.2.1⟩
  intro w₄ u₄ path₄ p₄
  exact (verdict c g p v hi f).reject.clash (rule path₄ p₄.1.1 p₄.1.2 p₄.2.1)
    ((verdict c g p v hi f).neg.stable path₄ p₄.2.2)

end

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem closedAt (lo : lt (closedC i j k) d)
    (ij : i ≠ j) (ik : i ≠ k) (small : lt x h) (known : Reads w i x y)
    (path : Point.Step (num 5) w o) :
    (verdict c g p v hi (closedC i j k)).pos o := by
  apply twoTests logic (cost := 1) lo ij ik small known path
  intro u z step own a b
  have l := subLow (subLow lo)
  obtain ⟨_,_,j₀,first⟩ := child tbl hi (argL l) own a
  obtain ⟨_,_,k₀,second⟩ := child tbl hi (argL (argR l)) j₀ b
  exact (verdict c g p v hi _).pos.stable step
    (edge tbl hi (argR (argR l)) k₀ own (earlier second first))

theorem hereditaryAt (lo : lt (hereditaryC i j k r) d)
    (ij : i ≠ j) (jk : j ≠ k) (jr : j ≠ r) (small : lt x h) (known : Reads w i x y)
    (path : Point.Step (num 7) w o) :
    (verdict c g p v hi (hereditaryC i j k r)).pos o := by
  let D := watch c g p d i y small
  apply logic.allYes (k := 6) (D := D) lo path known
  intro w₁ u₁ o₁ time t change
  have l := subLow lo
  rw [numeral 5] at time
  apply (logic.imp l).abstracted (P := D) _ time ((show Reads w₁ i x y from t).edit change ij)
  rintro u z step ⟨own,yes,no⟩
  obtain ⟨_,_,j₀,first⟩ := child tbl hi (argL l) (show Reads u i x y from own) yes
  exact (verdict c g p v hi (closedC j k r)).reject.clash
    (closedAt tbl logic (argR l) jk jr (firstSmall first small) j₀ step)
    ((verdict c g p v hi _).neg.stable step no)

theorem triAt (lo : lt (triC j k) d) (left : Reads w j x y) (right : Reads w k z e)
    (path : Point.Step (num 4) w o) :
    (verdict c g p v hi (triC j k)).pos o := by
  obtain ⟨u,time,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 2) (j := 2) path
  apply logic.orYes lo last
  rcases Blocks.compare x y z e with ⟨rfl,rfl⟩|prior|prior
  · exact .inl (same tbl hi (disjLow lo).1 (left.later time) (right.later time))
  · exact .inr (logic.orYes (disjLow lo).2 time
      (.inl (edge tbl hi (disjLow (disjLow lo).2).1 left right prior)))
  exact .inr (logic.orYes (disjLow lo).2 time
    (.inr (edge tbl hi (disjLow (disjLow lo).2).2 right left prior)))

theorem lineAt (lo : lt (lineC i j k) d)
    (ij : i ≠ j) (ik : i ≠ k) (small : lt x h) (known : Reads w i x y)
    (path : Point.Step (num 8) w o) :
    (verdict c g p v hi (lineC i j k)).pos o := by
  apply twoTests logic (cost := 4) lo ij ik small known path
  intro u z step own a b
  have l := subLow (subLow lo)
  obtain ⟨_,_,j₀,_⟩ := child tbl hi (argL l) own a
  obtain ⟨_,_,k₀,_⟩ := child tbl hi (argL (argR l)) own b
  exact triAt tbl logic (argR (argR l)) j₀ k₀ step

theorem ordinalAt (lo : lt (ordinalC i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r)
    (small : lt x h) (known : Reads w i x y) (path : Point.Step (num 11) w o) :
    (verdict c g p v hi (ordinalC i j k r)).pos o := by
  obtain ⟨u,time,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 9) (j := 2) path
  apply logic.andYes lo last
  · obtain ⟨m,first,tail⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 7) (j := 2) time
    apply logic.andYes (conjLow lo).1 tail
    · obtain ⟨_,start,rest⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 5) (j := 2) first
      exact (verdict c g p v hi _).pos.stable rest
        (closedAt tbl logic (conjLow (conjLow lo).1).1 ij ik small known start)
    exact hereditaryAt tbl logic (conjLow (conjLow lo).1).2 ij jk jr small known first
  obtain ⟨_,start,rest⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d)) (i := 8) (j := 1) time
  exact (verdict c g p v hi _).pos.stable rest
    (lineAt tbl logic (conjLow lo).2 ij ik small known start)

end
#print axioms ordinalAt
end LTF.TOP3.Command.Heredity.Expiry.Blocks
