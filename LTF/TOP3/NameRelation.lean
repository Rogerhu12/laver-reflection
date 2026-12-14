import LTF.TOP3.NameBinary

/-! The atomic comparisons and propositional operations on
arbitrary internal matrix codes. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}
variable {a b c e m r X δ : M} {P Q : Prop}
  {C : Chain T h H l X}
open LTF.I.Translate.Internal (high Fresh)
open LTF.I.Translate.Internal (loc natural emptyAt succAt opAt twoAt bin)
open LTF.SUPPLY.TranslatePositive (high_ne_low fresh_ne fresh_more)

open LTF.I.Translate.Internal (relationAt botCode)
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (growth : ∀ n, Grows L p d n)
include growth

theorem equalityClaim
    (left : Graph L p v hd δ a b (high δ) k)
    (right : Graph L p v hd δ a c (high (S δ)) m) :
    Claim L p v hd δ a (relationAt 0 δ b c) (k = m) := by
  apply claim_iff.mpr
  intro w o hc
  apply chooseTwo hd f growth (D := Test.top _) hc trivial o (le_refl _) left right
    (fun _ _ => trivial) (fun _ _ => trivial)
  intro u _ x y low
  exact (outEq g hd low x y).change
    ⟨fun h => (H6.Names.ord_inj h).2,fun h => congrArg beta h⟩

theorem membershipClaim
    (left : Graph L p v hd δ a b (high δ) k)
    (right : Graph L p v hd δ a c (high (S δ)) m) :
    Claim L p v hd δ a (relationAt 1 δ b c) (lt k m) := by
  apply claim_iff.mpr
  intro w o hc
  apply chooseTwo hd f growth (D := Test.top _) hc trivial o (le_refl _) left right
    (fun _ _ => trivial) (fun _ _ => trivial)
  intro u _ x y low
  exact (outMem g hd low x y).change
    ⟨fun h => ((H6.Names.comparable.mp h).resolve_left (lt_irrefl _)).2,
     fun h => H6.Names.comparable.mpr (.inr ⟨rfl,h⟩)⟩

omit growth g in
theorem falseClaim (δ a : M) : Claim L p v hd δ a (botCode M) False := by
  apply claim_iff.mpr
  intro w _ hc
  let b := equal (num 0 : M) (num 0)
  let q := quant (num 0) b
  have low : le (S (num 1)) (botCode M) := by
    have l : lt q (botCode M) := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
    exact le_trans (upLe (quantCharge (m := 1) (by decide) (num 0) b)) (succ_le_of_lt l)
  refine ⟨False.elim,?_⟩
  intro _ z e
  apply Test.after e low
  intro u step
  obtain ⟨y,h,r⟩ := Frame.last step
  apply f.double hc r
  have l := insideNeg hc
  apply f.allYes (k := 0) (D := Test.top _) l h trivial
  exact fun _ _ _ => f.self (subLow l) trivial

omit growth g in
theorem impClaim (u : Claim L p v hd δ a b P) (r : Claim L p v hd δ a c Q) :
    Claim L p v hd δ a (arrow b c) (P → Q) := by
  apply claim_iff.mpr
  intro w o hc
  exact f.outImp hc (claim_iff.mp u o (argL hc)) (fun _ => claim_iff.mp r o (argR hc))

omit growth g in
theorem bothClaim (u : Claim L p v hd δ a b P) (r : Claim L p v hd δ a c Q) :
    Claim L p v hd δ a (conj b c) (P ∧ Q) := by
  apply claim_iff.mpr
  intro w o hc
  exact f.outBoth hc (claim_iff.mp u o (conjLow hc).1)
    (fun _ => claim_iff.mp r o (conjLow hc).2)

#print axioms equalityClaim
#print axioms membershipClaim
#print axioms falseClaim
end LTF.TOP3.Command.Names
