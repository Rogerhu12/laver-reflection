import LTF.RULES.MatrixCheckedRank
import LTF.TOP3.MatrixRateCost
import LTF.TOP3.SyntaxCompress

/-! Replay the real checked tape on the shorter age carrier. Every
application uses the actual code bound of its major premise. The
generalization case uses its own checked conclusion. Thus no rule on
all unchecked codes below d is silently strengthened. -/
namespace LTF.RULES.MatrixShortRates
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.B.HeadCheck LTF.I.References
open LTF.E.Coded.PAQuery (Table)
open Syntax (peak payment score)
open Wire (checkedLow segmentLe)
variable {M : Type} [Ops M] [IsPA M]
  {s t₀ h H l b K R d B v X n o t q a u : M}
  {T : Table s t₀} {P : Slots T h M}
  {raw : M → M → M → Prop} {U : M → M → Prop}
  (C : Chain T h H l X) (p : Env.Finite P b)
  (lines : Lines C.series (Env.edit p d) (atomAt C.series raw U d b) K R B v d)
  (leaves : Leaves C.series (Env.slots p d) (atomAt C.series raw U d b) K R d)
  (hi : le (add R (S (S (peak d)))) H)
  (two : le (num 2) (peak d))

local notation "Costs" => RateCost C.series p K (peak d) d B v

include lines leaves hi two

private theorem frameHeight : le (add R (peak d)) H :=
  le_trans (add_le_add_left
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) R) hi

private theorem positive : lt (num 0) (peak d) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two

private theorem modus {a c n : M}
    (low : lt (arrow a c) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a c))
    (major : Costs n (arrow a c)) (minor : Costs n a) :
    Costs (add n (stages d)) c := by
  have small := MatrixCheckedRank.fits (positive C p lines leaves hi two) bound
  have spare := MatrixCheckedRank.spare two bound
  have left := argL low
  have chosen := choose C (Env.liftFinite p d) lines leaves
    (frameHeight C p lines leaves hi two) left spare
  apply rateWeaken
    (modusAt lines (frameHeight C p lines leaves hi two) low small chosen major minor)
  rw [add_comm (depth a)]
  exact add_le_add_left (depthFits left) n

private theorem generalize {a i n : M}
    (low : lt (quant i a) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (quant i a))
    (prior : Costs n a) : Costs (add n (stages d)) (quant i a) :=
  rateWeaken
    (generalizeAt lines (frameHeight C p lines leaves hi two) low
      (MatrixCheckedRank.fits (positive C p lines leaves hi two) bound) prior)
    (le_add_right ..)

private theorem fromOrigin {tail origin : M}
    (origins : Syntax.Origins d Costs o)
    (hit : Segment d (row u (one 0 origin) tail))
    (checked : Checked (row u (one 0 origin) tail) q) : Costs o q := by
  obtain ⟨eq,ok⟩ := Leaf.shorten checked rfl
  subst u
  obtain ⟨_,_,trace,_,_,onTape,_⟩ := hit.wire (drops_start _)
  exact origins q origin ⟨_,trace,onTape⟩ ok

/-- A mixed major can itself be an application rather than a checked
row. Its code bound is inherited from the actual checked implication
used by that application. -/
private theorem major {tail i b : M}
    (prev : Syntax.Previous d Costs t n)
    (place : LTF.I.References.Place t t tail i u) (hit : Segment d t)
    (side : LeftCase (fun _ => True) t u b) :
    lt b d ∧ MatrixCheckedRank.CodeBound (peak d) b ∧ Costs (add n (stages d)) b := by
  have su := hit.drop place.2.2.choose_spec
  rcases side with yes | ⟨f,g,s,w,c,eq,drop,mdata,hf,hg⟩
  · exact ⟨lt_of_lt_of_le (checkedLow yes.2.1) (segmentLe su),
      MatrixCheckedRank.segment su yes.2.1,
      rateWeaken (prev u yes.1 su b yes.2.1) (le_add_right ..)⟩
  have joined : Segment d (joinTape g s f) := by
    rw [eq] at su
    exact su.drop (drops_next _ (drops_start _))
  have sf := joined.drop drop
  have sg := joined.cut (c := g) ⟨s,f,metaSpan mdata,rfl⟩
  have bound := lt_of_lt_of_le (checkedLow hf.2.1) (segmentLe sf)
  have coded := MatrixCheckedRank.segment sf hf.2.1
  have low : lt b (impCode c b) :=
    lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)
  exact ⟨lt_trans low bound,MatrixCheckedRank.below low coded,
    modus C p lines leaves hi two bound coded
      (prev f hf.1 sf _ hf.2.1) (prev g hg.1 sg _ hg.2.1)⟩

private theorem minor {tail j v₀ a : M}
    (prev : Syntax.Previous d Costs t n)
    (place : LTF.I.References.Place t t tail j v₀) (hit : Segment d t)
    (side : RightCase (fun _ => True) t u v₀ a) : Costs n a := by
  have sv := hit.drop place.2.2.choose_spec
  rcases side with yes | ⟨c,s,y,b,eq,_,⟨w,cert⟩,yes⟩
  · exact prev v₀ yes.1 sv a yes.2.1
  exact prev c yes.1 (sv.cut (c := c) ⟨s,u,certSpan cert,eq⟩) a yes.2.1

private theorem step (origins : Syntax.Origins d Costs o) (budget : le o n)
    (prev : Syntax.Previous d Costs t n) (hit : Segment d t) (checked : Checked t q) :
    Costs (add (add n (stages d)) (stages d)) q := by
  have high : le o (add (add n (stages d)) (stages d)) :=
    le_trans budget (le_trans (le_add_right n (stages d)) (le_add_right _ _))
  have head : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) checked
  cases head with
  | logic _ _ _ _ _ | zf _ _ _ | scheme _ _ _ =>
    exact rateWeaken (fromOrigin C p lines leaves hi two origins hit checked) high
  | mp z tail i j a =>
    obtain ⟨_,u,v₀,pu,pv,left,right⟩ := decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ checked rfl
    have big := major C p lines leaves hi two prev pu hit left
    exact modus C p lines leaves hi two big.1 big.2.1 big.2.2
      (rateWeaken (minor C p lines leaves hi two prev pv hit right) (le_add_right ..))
  | gen z tail i x a =>
    obtain ⟨_,eq,u,drop,ok⟩ := generalization checked rfl
    have located := hit.drop (drops_next _ drop)
    have earlier : lt u (row z (three 2 i x a) tail) :=
      lt_of_le_of_lt (lt_succ.mp drop.2.1) (snd_lt_pair _ _)
    have bound := lt_of_lt_of_le (checkedLow checked) (segmentLe hit)
    have coded := MatrixCheckedRank.segment hit checked
    rw [eq] at bound coded ⊢
    exact rateWeaken
      (generalize C p lines leaves hi two bound coded (prev u earlier located a ok))
      (le_add_right ..)

private theorem priceDefined (o : M) :
    Definable (Syntax.Priced (add (peak d) (peak d)) d Costs o (stages d)) := by
  let m := add (peak d) (peak d)
  let Z := fun t => Segment d t → ∀ q, Checked t q → ∀ i, score m d t = i →
    Costs (payment o (stages d) i) q
  have same : Syntax.Priced m d Costs o (stages d) = Z := by
    funext t
    apply propext
    exact ⟨by rintro h a q b i rfl; exact h a q b,fun h a q b => h a q b _ rfl⟩
  rw [same]
  have located := Wire.segmentDef d
  have checked := Wire.checkedDef (M := M)
  have counted := Syntax.scoreDef m d
  have paid := rateCostDef C p lines hi (peak d)
  unfold Definable Z payment
  repeat' first
    | apply app₁ located
    | apply app₂ checked
    | apply app₂ counted
    | apply app₂ paid
    | apply dp_imp
    | apply dp_all
    | apply dt_mul
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem charge (origins : Syntax.Origins d Costs o) (t : M) :
    Syntax.Priced (add (peak d) (peak d)) d Costs o (stages d) t := by
  apply strong_induction_on t (priceDefined C p lines leaves hi two o)
  intro x prior hit q checked
  obtain ⟨i,record⟩ := Syntax.records (add (peak d) (peak d)) q
  rcases Syntax.firstOrSeen hit checked record with ⟨u,a,earlier,located,ok,old⟩ | fresh
  · exact rateWeaken
      (rateReuse C p lines hi (peak d) located ok hit checked old record
        (prior u earlier located a ok))
      (Syntax.paymentMono o (stages d)
        (Syntax.scoreMono (add (peak d) (peak d)) d (le_of_lt earlier)))
  have low := lt_of_le_of_lt (zero_le _) (fresh q (checkedLow checked))
  obtain ⟨j,eq⟩ := pos_is_succ low
  rw [eq,Syntax.paymentNext]
  refine step C p lines leaves hi two origins (le_add_right ..) ?_ hit checked
  intro u earlier located a ok
  have less := fresh u earlier
  rw [eq] at less
  exact rateWeaken (prior u earlier located a ok)
    (Syntax.paymentMono o (stages d) (lt_succ.mp less))

theorem compressed (origins : Syntax.Origins d Costs o)
    (hit : Segment d t) (checked : Checked t q) :
    Costs (payment o (stages d) (stages d)) q :=
  rateWeaken (charge C p lines leaves hi two origins t hit q checked)
    (Syntax.paymentMono o (stages d) (Syntax.scoreCeiling ..))

#print axioms charge
#print axioms compressed
end LTF.RULES.MatrixShortRates
