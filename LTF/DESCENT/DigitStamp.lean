import LTF.DESCENT.DigitDouble
import LTF.RULES.TrialDigitAsk
import LTF.TOPJOIN.Early

/-! One crossing suffices to fit the newly decided digit below the
first translated column. This leaves two steps for its doubleton
and three steps for the numerical decisions and requests. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Site fieldFrame SlotAt Keeps AuxSlot AnySlot AuxStart Written
  Input inputAt inputPoint inputDef motion afterStep putSlot putLater readSlot)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}
  {w o last : Site L (finite g p) d} {pos : lt (num 0) h}
  {B : Test (fieldFrame L (finite g p) d)}

def Early (pos : lt (num 0) h) (i : M) (w : Site L (finite g p) d) :=
  (∃ n, At w i n ∧ Names.Fits (w.atTime (num 0) (num 0)) n) ∨ Out pos w i

theorem Early.fit (hr : lt (S (num 0)) H) (a : Early pos i w) (v : At w i n) :
    Names.Fits (w.atTime (num 0) (num 0)) n := by
  rcases a with ⟨m,t,u⟩|q
  · rw [← t.unique v]
    exact u
  exact (Out.conflict hr q v).elim

theorem Early.map (a : Early pos i w) (m : MapAt pos i w o)
    (l : le (w.atTime (num 0) (num 0)) (o.atTime (num 0) (num 0))) : Early pos i o := by
  rcases a with ⟨n,t,u⟩|q
  · exact .inl ⟨n,m.value _ (le_refl _) _ t,u.mono l⟩
  exact .inr (m.refuse _ (le_refl _) q)

noncomputable def early (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H)
    (i : M) : Test (fieldFrame L (finite g p) d) where
  holds := Early pos i
  stable e a := a.map (MapAt.step hr pos i e)
    (by rw [Pinned.Step.atTime e]; exact le_refl _)
  cov := by
    intro w o e a
    obtain ⟨j,q⟩ := motion e
    apply a.map (MapAt.move hr pos i e)
    unfold Pinned.atTime image
    rw [q.acts.action]
    exact T.act_ge (T.action_bound _ _) _

theorem earlyDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d k : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H) :
    Written (L := c.series) (p := finite g p) (d := d) (Early pos) k := by
  let F := fun i a => (∃ j u e n v, Input c a j u e ∧ Value p raw d u e i n ∧
    ActionAt T j (c.series.col (num 0) (num 0)) v ∧ Names.Fits v n) ∨
    Refused c.series g p d i a
  refine ⟨F,?_,?_⟩
  · unfold Definable₂ F
    repeat' first
      | apply app₄ (inputDef c)
      | apply app₄ (valueDef g p pos d)
      | apply app₂ (refusedDef c g p pos d)
      | apply app₂ Names.fitsDef
      | apply dpActionAt
      | apply dp_or
      | apply dp_ex
      | apply dp_and
      | apply dt_var
      | apply dt_const
  intro i _ w
  apply or_congr _ (refusedAt pos hr w i)
  constructor
  · rintro ⟨j,u,e,n,v,t,a,⟨_,rfl⟩,f⟩
    obtain ⟨rfl,rfl,rfl⟩ := (inputAt w).mp t
    exact ⟨n,a,f⟩
  rintro ⟨n,a,f⟩
  exact ⟨_,_,_,n,_,inputPoint w,a,⟨w.row.small,rfl⟩,f⟩

noncomputable def stamp (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H)
    (i : M) : Test (fieldFrame L (finite g p) d) :=
  (LTF.RULES.LongTrial.Number.post (requests M) L g p d pos hr i).both
    ((doubles L g p d i).both (early L g p d pos hr i))

theorem stampDef (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d k : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H) :
    TOPJOIN.Indexed (stamp c.series g p d pos hr) k := by
  have paid : Written (L := c.series) (p := finite g p) (d := d)
      (Paid (requests M) pos) k := postDef c g p d k pos hr (requests M)
  exact paid.both ((doublesDef c g p d k).both (earlyDef c g p d k pos hr))

theorem stampKeep (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) (pos : lt (num 0) h) (hr : lt (S (num 0)) H)
    (low : lt i x) (away : ∀ j, AuxSlot i j → j ≠ x) :
    Keeps (stamp L g p d pos hr i) x := by
  intro w o e t
  have z : Early pos i w := t.2.2
  refine ⟨postKeep (requests M) L g p d pos hr low away e t.1,
    doublesKeep L g p d low (away _ (.inr (.inr (.inl rfl)))) e t.2.1,
    z.map (MapAt.edit pos low e) ?_⟩
  unfold Pinned.atTime
  rw [← e.1]
  exact le_refl _

private def started (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (d : M) : Test (fieldFrame L (finite g p) d) where
  holds w := lt (num 0) w.point.time
  stable e t := Pinned.Step.past e t
  cov e t := by rw [Pinned.Move.time e]; exact t

private theorem paidOff (hr : lt (S (num 0)) H) (pos : lt (num 0) h)
    (L : Series T h H l) (g : Graded P raw rank s) (p : Env.Finite P b) (d i : M) :
    Keeps (LTF.RULES.LongTrial.Number.post (requests M) L g p d pos hr i) (doubleSlot i) := by
  intro w o e t
  change Paid (requests M) pos i w at t
  have hit : AuxSlot i (doubleSlot i) := .inr (.inr (.inl rfl))
  apply ready (requests M) hr t.1 (MapAt.edit pos (auxWide hit) e)
  · exact fun _ q => At.keeps _ (tagNe (a := 12) (b := 18) (by decide) _ _) e (t.2.1 _ q)
  exact fun _ q => At.keeps _ (tagNe (a := 11) (b := 18) (by decide) _ _) e (t.2.2 _ q)

open Names (Ok beta)

private theorem writeAfter (R : Request M) (hr : lt (S (num 0)) H)
    (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → x ≠ probeSlot i → Keeps B x)
    (path : Pinned.Step (add (num 2) n) w o)
    (b : B w) (ok : ∀ j, le j i → Known pos w j) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Paid R pos i y := by
  obtain ⟨a,early,tail⟩ := Pinned.Step.split path
  obtain ⟨v,vfit,vsel⟩ := At.available w i
  obtain ⟨t,tfit,tsel⟩ := R.available w i
  have next : AuxSlot i (nextSlot i) := .inr (.inl rfl)
  have wit : AuxSlot i (witness i) := .inl rfl
  obtain ⟨a₁,z₁,path₁,change₁,atV⟩ :=
    put tail (auxRoom width low next) (fitAfter vfit early)
  have small : Ok s (a₁.point.col (num 0)) (beta t) := by
    rw [← change₁.2.2.1]
    exact fitAfter tfit early
  obtain ⟨a₂,z₂,path₂,change₂,atT⟩ := put path₁ (auxRoom width low wit) small
  have via := ((MapAt.step hr pos i early).trans
    (MapAt.edit pos (auxWide next) change₁)).trans (MapAt.edit pos (auxWide wit) change₂)
  have bn := free _ next (tagNe (a := 12) (b := 19) (by decide) _ _) change₁ (B.stable early b)
  refine ⟨a₂,z₂,path₂,free _ wit (tagNe (a := 11) (b := 19) (by decide) _ _) change₂ bn,ready R hr ok via ?_ ?_⟩
  · intro m h
    rw [← vsel m h]
    exact At.keeps _ (tagNe (a := 12) (b := 11) (by decide) _ _) change₂ atV
  intro m h
  rw [← tsel m h]
  exact atT

private theorem advanceAfter (R : Request M) (hr : lt (S (num 0)) H)
    (width : le (pair (num 20) k) d) (low : lt i k)
    (free : ∀ x, AuxSlot i x → x ≠ probeSlot i → Keeps B x)
    (path : Pinned.Step (add (num 3) n) w o)
    (b : B w) (old : ∀ j, lt j i → Paid R pos j w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Paid R pos i y := by
  let A := ledger L g p d pos hr i
  have prior : A w := fun j l => (old j l).1 _ (le_refl _)
  rw [numeral 2,succ_add] at path
  obtain ⟨a,z,h,⟨keep,past⟩,now⟩ :=
    decideAt hr (B := B.both A) pos i path ⟨b,prior⟩
  apply writeAfter R hr width low free h keep
  intro j l
  rcases l with lt|rfl
  · exact past j lt
  exact now

theorem placeStamp (hr : lt (S (num 0)) H) (width : le (pair (num 20) k) d)
    (low : lt i k) (free : ∀ x, AuxSlot i x → x ≠ probeSlot i → Keeps B x)
    (path : Pinned.Step (add (num 6) n) w o) (b : B w) (time : lt (num 0) w.point.time)
    (old : ∀ j, lt j i → Paid (requests M) pos j w) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ stamp L g p d pos hr i y := by
  let U := B.both (started L g p d)
  let A := LTF.RULES.LongTrial.Number.post (requests M) L g p d pos hr i
  have openU (x : M) (q : AuxSlot i x) (ne : x ≠ probeSlot i) : Keeps U x := by
    intro w o e t
    exact ⟨free x q ne e t.1,by change lt (num 0) o.point.time; rw [← e.2.1]; exact t.2⟩
  have openA : Keeps (U.both A) (doubleSlot i) := by
    intro w o e t
    exact ⟨openU _ (.inr (.inr (.inl rfl))) (tagNe (a := 18) (b := 19) (by decide) _ _) e t.1,paidOff hr pos L g p d i e t.2⟩
  rw [num_add 3 3,add_assoc] at path
  obtain ⟨u,v,step,h,pay⟩ := advanceAfter (requests M) hr width low openU path ⟨b,time⟩ old
  rw [num_add 2 1,add_assoc,numeral 0,succ_add,zero_add] at step
  obtain ⟨a,z,tail,⟨⟨ok,start⟩,paid⟩,dbl⟩ :=
    placeDouble hr width low openA step ⟨h,pay⟩
  obtain ⟨q,y,r,c,last⟩ := tail.cross (i := num 0) start (lt_trans (lt_succ_self (num 0)) hr)
  refine ⟨y,r,last,B.cov c.move ok,A.cov c.move paid,(doubles L g p d i).cov c.move dbl,?_⟩
  have known : Known pos a i := paid.1 _ (le_refl _)
  have m := MapAt.move hr pos i c.move
  rcases known with ⟨n,t⟩|v
  · exact .inl ⟨n,m.value _ (le_refl _) _ t,t.fit.mono (le_of_lt c.high)⟩
  exact .inr (m.refuse _ (le_refl _) v)

#print axioms stampDef
#print axioms placeStamp
end LTF.DESCENT.Digit
