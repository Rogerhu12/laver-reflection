import LTF.L1.Clock
import LTF.Endpoint.Rows
import LTF.A.Numerals

/-!
# A trial budget for the whole tape

Choose i = (d+323)+(b+a) before choosing the trial, its valuation or any
checked suffix.  The batch, including its test on *every* index j < i,
is unaltered.  The two zero-cell calculations below specialize the
column argument of LW/Cells at 84cacc7 to the new selection.
-/
namespace LTF.H6.Time
open Laver.Arith
open LTF.A.Model
open LTF.I.Lines (Reading)
open LTF.F.Internal
open LTF.L1
open LTF.G.UnitPA.Coded (start)

set_option maxRecDepth 4096

def count : Term 3 := .add (.add (.var 0) (.num 323)) (.add (.var 2) (.var 1))
def enough : Form 4 := .eq (.var 0) count.lift

def diagram (p : I.Plan) : Triple.Diagram := { p.schedule.diagram with enough := enough }
def localCtx (p : I.Plan) : Context 6 := Finite.localCtx I.datum (diagram p)
def context (r : Reading) : Context 7 := (I.Lines.table r.truth).ctx (localCtx r.plan)
def selected (r : Reading) : Context 8 :=
  I.Instruction.schemeAt (.var 1) (.var 0) :: raiseCtx (I.Lines.active :: context r)
def qualified (r : Reading) (q : I.Query 8) : Context 8 := q.law :: selected r

theorem unchanged (p : I.Plan) : I.datum.batch (diagram p) = p.schedule.batch := rfl

theorem length {Γ : Context 3} : Proof Γ (.ex enough) := .exI count (.refl count)

theorem readList (p : I.Plan) {Δ : Context 3} :
    Proof Δ (.all (.all (.imp (I.datum.finalAt (diagram p)) (.ex (diagram p).values)))) := by
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  have both := (Proof.here (I.datum.finalAt (diagram p))
    (raiseCtx (raiseCtx Δ))).snd.snd
  exact Valuation.swap (Valuation.passes p.test) both

theorem finalAt (p : I.Plan) :
    Proof (localCtx p) (I.datum.finalAt (diagram p)).lift := .hyp (.tail _ (.head _))

theorem selectedTrial (r : Reading) : Proof (selected r) I.Trial.atTriple.lift.lift.lift := by
  have t : Proof (localCtx r.plan) I.Trial.atTriple.lift := (finalAt r.plan).snd.fst.fst
  have u : Proof (context r) I.Trial.atTriple.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk (u.more I.Lines.active)).more _

theorem make (r : Reading) : E.Coded.restriction.Make (selected r) :=
  E.Coded.makeTrial (selectedTrial r)

theorem qualify (r : Reading)
    (domain : E.Coded.restriction.Domain (selected r))
    (forward : E.Coded.restriction.Forward (selected r))
    (reverse : E.Coded.restriction.Reverse (selected r)) :
    Proof (selected r) E.Coded.restriction.law :=
  E.Coded.restriction.qualify (make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse

theorem selectedCount (r : Reading) :
    Proof (selected r) (.eq (.var 4) (.add (.add (.var 5) (.num 323))
      (.add (.var 7) (.var 6)))) := by
  have t : Proof (localCtx r.plan) enough.lift.lift := (finalAt r.plan).fst
  have u : Proof (context r) enough.lift.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk (u.more I.Lines.active)).more _

open LTF.B.HeadCheck (row one)

theorem rowHeight {M : Type} [Ops M] [IsPA M] (m u p : M) :
    lt (add m (num 3)) (row u (one 0 (one 8 m)) p) := by
  rw [numeral 2, numeral 1, numeral 0, add_succ, add_succ, add_succ, add_zero]
  have h : lt (S m) (one 8 m) :=
    lt_of_le_of_lt (succ_le_of_lt (fst_lt_pair m (num 0))) (snd_lt_pair _ _)
  have k : lt (S (S m)) (pair (one 8 m) (num 0)) :=
    lt_of_le_of_lt (succ_le_of_lt h) (fst_lt_pair _ _)
  have l : lt (S (S (S m))) (one 0 (one 8 m)) :=
    lt_of_le_of_lt (succ_le_of_lt k) (snd_lt_pair _ _)
  exact lt_trans l (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _)
    (lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _))))

theorem heightBound (r : Reading) :
    Proof (selected r) (.lt Reading.height (.var 1)) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := ctx _ (.head _)
  simp only [I.Instruction.schemeAt, I.Instruction.starts, sat_ex, sat] at tag
  obtain ⟨u,p,h⟩ := tag
  change ρ 1 = row u (one 0 (one 8 (ρ 0))) p at h
  change lt (add (ρ 0) (num 3)) (ρ 1)
  rw [h]
  exact rowHeight _ _ _

theorem suffixBound (r : Reading) :
    Proof (selected r) (.neg (.lt (.var 5) (.var 1))) := by
  have e : Proof (I.Lines.active :: context r) (.neg (.lt (.var 4) (.var 0))) := by
    apply I.consequence
    intro M _ _ ρ ctx
    have h : sat ρ I.Lines.active := ctx _ (.head _)
    rw [I.Lines.active,sat_and] at h
    have s := h.1
    rw [I.Lines.suffix,sat_ex] at s
    obtain ⟨x,hx⟩ := s
    have d := (sat_suffix ..).mp hx
    exact not_lt_of_le (lt_succ.mp d.2.1)
  exact (A.Outer.wk e).more _

/-- Reassociate the variable-dependent bound without evaluating the
variable. This is valid in models with nonstandard indices. -/
theorem cost {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) :
    val ρ (I.Query.lastIndex G.UnitPA.Coded.start (.num 8)) = add (ρ 0) (num 322) := by
  let t : Term 0 := I.Query.lastIndex (.add (.num 2) (.num 162)) (.num 8)
  have e : val (M := M) Fin.elim0 t = num 322 := sound (A.Outer.norm t) Fin.elim0
  rw [← e]
  simp only [t,I.Query.lastIndex,G.UnitPA.Coded.start,G.UnitPA.Coded.index,val,
    I.Query.distance,add_assoc]

/-- The anchored visit and the orbit-dependent visit both fit the
very same trial, even when m and d are nonstandard. -/
theorem budgetFrom {Γ : Context 8}
    (cnt : Proof Γ (.eq (.var 4) (.add (.add (.var 5) (.num 323)) (.add (.var 7) (.var 6)))))
    (height : Proof Γ (.lt Reading.height (.var 1)))
    (bound : Proof Γ (.neg (.lt (.var 5) (.var 1)))) : Proof Γ Clock.budget := by
  apply I.consequence
  intro M _ _ ρ ctx
  have i : ρ 4 = add (add (ρ 5) (num 323)) (add (ρ 7) (ρ 6)) :=
    soundCtx cnt ρ ctx
  have large : le (add (ρ 5) (num 323)) (S (ρ 4)) := by
    rw [i]
    exact .inl (lt_succ.mpr (le_add_right _ _))
  have ht : lt (add (ρ 0) (num 3)) (ρ 1) := soundCtx height ρ ctx
  have suf : le (ρ 1) (ρ 5) := le_of_not_lt (soundCtx bound ρ ctx)
  have small : le (ρ 0) (ρ 5) := le_trans (le_add_right (ρ 0) (num 3)) (le_trans (le_of_lt ht) suf)
  have price : le (num 322 : M) (num 323) := by
    rw [numeral 322]
    exact .inl (lt_succ_self _)
  have anchored : val ρ (I.Query.lastIndex (.num 165) (.num 8)) = num 323 :=
    sound (A.Outer.norm (I.Query.lastIndex (.num 165) (.num 8))) (M := M) Fin.elim0
  rw [Clock.budget,sat_and]
  change (¬ lt (S (ρ 4)) (val ρ (I.Query.lastIndex (.num 165) (.num 8)))) ∧
    (¬ lt (S (ρ 4)) (val ρ (I.Query.lastIndex start (.num 8))))
  rw [anchored,cost]
  exact ⟨not_lt_of_le (le_trans (le_add_left _ _) large),
    not_lt_of_le (le_trans (add_le_add_right small _)
      (le_trans (add_le_add_left price _) large))⟩

theorem budget (r : Reading) : Proof (selected r) Clock.budget :=
  budgetFrom (selectedCount r) (heightBound r) (suffixBound r)

open LTF.D.Internal (readF below)
open LTF.D.Internal.Supply (Fields usable column adjacent radix hide slots)
open LTF.E.Coded (lookup legal coord rangeF headAt colAt first)

variable {M : Type} [Ops M] {n : Nat}

private def DigitAt (d z i x : M) : Prop :=
  lt x d ∧ ∃ q, lt q (S z) ∧ ∃ t, lt t (pow d i) ∧
    z = add t (mul (pow d i) (add x (mul d q)))

private theorem satDigit (ρ : Fin n → M) (d z i x : Term n) :
    sat ρ (readF d z i x) ↔ DigitAt (val ρ d) (val ρ z) (val ρ i) (val ρ x) := by
  simp only [readF, digitF, BForm.toForm, sat_and, sat_ex, sat, val_lift, val, DigitAt, S] <;> rfl

private def HasHead (s h X k : M) : Prop :=
  ∃ c a, DigitAt (pow s (S h)) X k c ∧ DigitAt s c (num 0) a

private theorem fromColumn (ρ : Fin n → M) (H s U : Term n)
    (h : sat ρ (column H s U)) (pos : lt (num 0) (val ρ H)) :
    ∃ a, DigitAt (val ρ s) (val ρ U) (num 0) a := by
  simp only [column, below, adjacent, sat_ex, sat_and, satDigit, sat, val_lift] at h
  obtain ⟨a,b,ha,_⟩ := h (num 0) pos
  exact ⟨a,ha⟩

private theorem fromUsable (ρ : Fin n → M) (len H s N B X : Term n)
    (h : sat ρ (usable len H s N B X)) (pos : lt (num 0) (val ρ H))
    (k : M) (hk : lt k (S (val ρ len))) : HasHead (val ρ s) (val ρ H) (val ρ X) k := by
  simp only [usable, below, sat, sat_ex, sat_and] at h
  have step := h k
  rw [val_lift] at step
  obtain ⟨c,hc,col,_⟩ := step hk
  obtain ⟨a,ha⟩ := fromColumn _ _ _ _ col (by simpa only [val_lift] using pos)
  simp only [satDigit, radix, Laver.Arith.next, val_lift, val] at hc
  simp only [val_lift] at ha
  exact ⟨c,a,hc,ha⟩

private def DataAt (z len : M) : Prop :=
  ∃ s H N B P X L R,
    z = pair s (pair H (pair N (pair B (pair P (pair X (pair L (pair R (num 0)))))))) ∧
    (∃ b, DigitAt s B H b) ∧ (∀ k, le k len → HasHead s H X k) ∧
    (∃ p tail, L = pair p tail)

private theorem checkedData [IsPA M] (ρ : Fin n → M) (f : Fields n)
    (h : sat ρ f.checked) : DataAt (val ρ f.z) (S (val ρ f.count)) := by
  simp only [Fields.checked, Fields.common, Fields.facts, sat_and] at h
  have facts := h.1.2
  have pos : lt (num 0) (val ρ f.w.H) := lt_of_le_of_lt (zero_le (num 5)) facts.1.1
  have base := facts.2.2.1.2.1
  rw [satDigit] at base
  have heads := fromUsable ρ _ _ _ _ _ _ facts.2.2.2.2.2.1 pos
  refine ⟨val ρ f.w.s, val ρ f.w.H, val ρ f.w.M, val ρ f.B, val ρ f.w.P,
    val ρ f.X, val ρ f.w.left.code, val ρ f.w.right.code, h.1.1,
    ⟨_,base⟩, fun k hk => heads k (lt_succ.mpr hk), ?_⟩
  let u := f.w.left
  exact ⟨val ρ u.p, pair (val ρ u.a) (pair (val ρ u.b) (pair (val ρ u.c)
    (pair (val ρ u.d) (pair (val ρ u.e) (pair (val ρ u.f) (num 0)))))), rfl⟩

open LTF.D.Internal.Supply (trial5 trial4 trial3 trial pad)

private theorem dataOfTrial [IsPA M] (ρ : Fin 8 → M)
    (h : sat ρ I.Trial.atTriple.lift.lift.lift) : DataAt (ρ 3) (S (ρ 4)) := by
  change sat ρ trial5.lift.lift.lift at h
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,
    trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub,trial] at h
  obtain ⟨η,hη,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ h
  have r : η 31 = ρ 3 := e 0
  have i : η 32 = ρ 4 := e 1
  rw [← r,← i]
  exact checkedData η slots hη

private theorem lookupAt {ρ : Fin 8 → M} (k : M)
    (data : DataAt (ρ 3) (S (ρ 4))) (lo : le (num 1) (S (ρ 4)))
    (hi : le k (S (ρ 4))) : sat (ext k ρ) (Clock.bot Clock.cells) := by
  obtain ⟨s,H,N,B,P,X,L,R,code,⟨b,hb⟩,heads,p,t,left⟩ := data
  obtain ⟨u,v,hc,hv⟩ := heads k hi
  obtain ⟨w,a,hw,ha⟩ := heads (num 1) lo
  simp only [Clock.bot,sat_inst,Clock.cells,lookup,hide,sat_ex,sat_and,
    legal,coord,rangeF,headAt,colAt,first,satDigit]
  refine ⟨s,H,N,B,P,X,L,R,code,⟨b,hb,v,⟨u,hc,hv⟩,?_,?_⟩,a,⟨w,hw,ha⟩,p,
    ⟨t,left⟩,?_,?_⟩
  · exact fun h => (h rfl).elim
  · exact fun h => (h rfl).elim
  · exact fun _ h => (h rfl).elim
  · exact fun h => (h rfl).elim

theorem inputsFrom {Γ : Context 8} (trial : Proof Γ I.Trial.atTriple.lift.lift.lift) :
    Proof (Clock.clock :: raiseCtx Γ) (Clock.bot Clock.cells) := by
  apply I.consequence
  intro N _ _ σ ctx
  let ρ : Fin 8 → N := fun j => σ j.succ
  have sel : SatCtx ρ Γ := F.Joint.Decode.shrink (F.Joint.Decode.pop ctx)
  have data := dataOfTrial ρ (soundCtx trial ρ sel)
  have h : sat σ Clock.clock := ctx _ (.head _)
  rw [Clock.clock,sat_and,Clock.bot,sat_inst,sat_inst,E.Coded.window,sat_and] at h
  have hi : le (σ 0) (S (ρ 4)) :=
    le_trans (le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
      (le_add_right _ _)) (le_add_right _ _)) (le_of_not_lt h.2.2)
  have lo : le (num 1) (S (ρ 4)) := by rw [numeral 0]; exact succ_le_of_lt (zero_lt_succ _)
  have eq : σ = ext (σ 0) ρ := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [eq]
  exact lookupAt (σ 0) data lo hi

theorem inputsFor (r : Reading) :
    Proof (Clock.clock :: raiseCtx (selected r)) (Clock.bot Clock.cells) :=
  inputsFrom (selectedTrial r)

/-- An actual guard at legal zero inputs. Does not use E01–03, an old
element, a cover, a supposed order, or a comparison at the upper level. -/
theorem window (r : Reading) : Proof (selected r) Endpoint.available :=
  Clock.permitted (budget r).fst (budget r).snd (inputsFor r)

#print axioms budget
#print axioms window
#print axioms make
#print axioms readList

open LTF.Endpoint (q permitted replies found)

private theorem zeroPair {n : Nat} (σ : Fin n → M) (p : Form (n+2)) :
    sat σ ((p.inst (.num 0)).inst (.num 0)) ↔
      sat (ext (num 0) (ext (num 0) σ)) p := by
  rw [sat_inst,sat_inst] <;> rfl

private theorem zeroTest (σ : Fin 13 → M) (hx : σ 2 = num 0) (hy : σ 1 = num 0)
    (h : sat σ E.Coded.gate) : sat σ E.Coded.compareAt := by
  simp only [E.Coded.gate, E.Coded.compareAt, E.Coded.usingZ, E.Coded.lookup,
    hide, sat_ex, sat_and] at h ⊢
  obtain ⟨S,H,N,B,P,X,L,R,trial,recEq,_⟩ := h
  refine ⟨S,H,N,B,P,X,L,R,trial,recEq,?_⟩
  intro neg
  have bots : sat (ext R (ext L (ext X (ext P (ext B (ext N (ext H (ext S σ))))))))
      (.and (.eq (.var 10) (.num 0)) (.eq (.var 9) (.num 0))) :=
    (sat_and ..).mpr ⟨hx,hy⟩
  exact (neg bots).elim

/-- Original trial and corresponding record, with all fields still
arbitrary in the arithmetic model. -/
private def ticket (s H n b p x l u : M) : M :=
  pair s (pair H (pair n (pair b (pair p (pair x (pair l (pair u (num 0))))))))

private def descriptor (s H n b p x l : M) : M :=
  pair s (pair H (pair n (pair b (pair x (pair (num 3)
    (pair (num 4) (pair p (pair l (pair (num 1) (pair (num 2) (num 0)))))))))))

private theorem atTicket [IsPA M] {ρ : Fin 8 → M} {s H n b p x l u z : M}
    (code : ρ 3 = ticket s H n b p x l u) (hz : sat (ext z ρ) q.record) :
    z = descriptor s H n b p x l := by
  change sat (ext z ρ) E.Coded.record at hz
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s',H',n',b',p',x',l',u',src,out⟩ := hz
  have src' : ρ 3 = ticket s' H' n' b' p' x' l' u' := src
  have h := code.symm.trans src'
  unfold ticket at h
  obtain ⟨rfl,rest1⟩ := pair_inj h
  obtain ⟨rfl,rest2⟩ := pair_inj rest1
  obtain ⟨rfl,rest3⟩ := pair_inj rest2
  obtain ⟨rfl,rest4⟩ := pair_inj rest3
  obtain ⟨rfl,rest5⟩ := pair_inj rest4
  obtain ⟨rfl,rest6⟩ := pair_inj rest5
  obtain ⟨rfl,_⟩ := pair_inj rest6
  exact out

/-- Two history witnesses are forced to have the same descriptor.
The last (right) cell is absent from the descriptor. -/
theorem uniqueRecord [IsPA M] (ρ : Fin 8 → M) {z w : M} (hz : sat (ext z ρ) q.record)
    (hw : sat (ext w ρ) q.record) : z = w := by
  change sat (ext z ρ) E.Coded.record at hz
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at hz
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at hz
  obtain ⟨s,H,n,b,p,x,l,u,src,out⟩ := hz
  have left : z = descriptor s H n b p x l := out
  have right := atTicket (ρ := ρ) (s := s) (H := H) (n := n) (b := b)
    (p := p) (x := x) (l := l) (u := u) src hw
  exact left.trans right.symm

/-- The actual lookup of column k+1 is needed even for the two zero
cells. Project the head of that column out of the same usable segment. -/
theorem guardFrom [IsPA M] {Γ : Context 8} (trial : Proof Γ I.Trial.atTriple.lift.lift.lift) (ρ : Fin 8 → M) (ctx : SatCtx ρ Γ)
    (z k : M) (hz : sat (ext z ρ) q.record) (hk : sat (ext k ρ) permitted) :
    sat (ext (num 0) (ext (num 0) (ext k (ext z ρ)))) q.guard := by
  have hi : le (S k) (S (ρ 4)) := by
    have w : sat (ext k ρ) (Clock.bot E.Coded.window) := ((sat_and ..).mp
      ((sat_and ..).mp hk).2).1
    rw [Clock.bot,sat_inst,sat_inst,E.Coded.window,sat_and] at w
    exact le_trans (le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
      (le_add_right _ _)) (le_of_not_lt w.2)
  obtain ⟨s,H,n,b,p,x,l,u,code,⟨base,hb⟩,heads,_⟩ :=
    dataOfTrial ρ (soundCtx trial ρ ctx)
  have tag := atTicket (ρ := ρ) (s := s) (H := H) (n := n) (b := b)
    (p := p) (x := x) (l := l) (u := u) code hz
  obtain ⟨c,v,hc,hv⟩ := heads (S k) hi
  let σ := ext (num 0) (ext (num 0) (ext k (ext z ρ)))
  have gate : sat (ext (S k) σ) E.Coded.gate := by
    simp only [E.Coded.gate,E.Coded.usingZ,lookup,hide,sat_ex,sat_and,
      legal,coord,headAt,colAt,satDigit]
    refine ⟨s,H,n,b,p,x,l,u,code,tag,base,hb,v,⟨c,hc,hv⟩,?_,?_⟩
    · exact fun h => (h rfl).elim
    · exact fun h => (h rfl).elim
  change sat σ ((Form.and E.Coded.gate E.Coded.compareAt).inst (Laver.Arith.next (.var 2)))
  exact (sat_inst ..).mpr ((sat_and ..).mpr ⟨gate,zeroTest _ rfl rfl gate⟩)

theorem guardAt [IsPA M] (r : Reading) (ρ : Fin 8 → M) (ctx : SatCtx ρ (selected r))
    (z k : M) (hz : sat (ext z ρ) q.record) (hk : sat (ext k ρ) permitted) :
    sat (ext (num 0) (ext (num 0) (ext k (ext z ρ)))) q.guard :=
  guardFrom (selectedTrial r) ρ ctx z k hz hk

def zeroGuard : Form 10 := (q.guard.inst (.num 0)).inst (.num 0)

theorem guard (r : Reading) :
    Proof (selected r) (.all (.imp q.record (.all
      (.imp (skip permitted) zeroGuard)))) := by
  apply I.consequence
  intro N _ _ ρ ctx z hz k hk
  exact (zeroPair (ext k (ext z ρ)) q.guard).mpr
    (guardAt r ρ ctx z k hz ((I.sat_skip ρ z k permitted).mp hk))

/-- The answer comes from the record's own universal comparison. No
global domain or comparison sequent is required in this projection. -/
theorem answerFrom {Γ : Context 8} (trial : Proof Γ I.Trial.atTriple.lift.lift.lift)
    (win : Proof Γ Endpoint.available) :
    Proof Γ (.all (.imp q.record (.imp replies found))) := by
  apply I.consequence
  intro N _ _ ρ ctx z hz ans
  obtain ⟨k,hk⟩ := (sat_ex ρ permitted).mp (soundCtx win ρ ctx)
  let o : N := num 0
  let σ := ext o (ext o (ext k (ext z ρ)))
  have sc : sat σ (I.Query.insertRecord q.scope) :=
    (G.UnitPA.Data.insert q.scope ρ k o o z).mpr
      ((zeroPair (ext k ρ) q.scope).mp ((sat_and ..).mp hk).2)
  have read : sat σ q.read :=
    ((sat_iff ..).mp (ans k o o sc)).mpr (guardFrom trial ρ ctx z k hz hk)
  exact (sat_ex ..).mpr ⟨k,(sat_and ..).mpr
    ⟨(I.sat_skip ρ z k permitted).mpr hk,(zeroPair _ q.read).mpr read⟩⟩

theorem answer (r : Reading) :
    Proof (selected r) (.all (.imp q.record (.imp replies found))) :=
  answerFrom (selectedTrial r) (window r)

theorem response (r : Reading) :
    Proof (qualified r q) (.ex (.and q.record (.and replies found))) := by
  apply I.consequence
  intro N _ _ ρ ctx
  have sel : SatCtx ρ (selected r) := F.Joint.Decode.pop ctx
  have law : sat ρ (.ex (.and q.record replies)) := ctx _ (.head _)
  obtain ⟨z,hz⟩ := (sat_ex ..).mp law
  obtain ⟨recEq,ans⟩ := (sat_and ..).mp hz
  exact (sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨recEq,(sat_and ..).mpr
    ⟨ans,soundCtx (answer r) ρ sel z recEq ans⟩⟩⟩

/-- A descriptor constructed separately from the trial does not
need its own reply field. It coincides with the one from the law. -/
theorem resolved (r : Reading) :
    Proof (qualified r q) (.all (.imp q.record (.and replies found))) := by
  apply I.consequence
  intro N _ _ ρ ctx z hz
  obtain ⟨w,hw⟩ := (sat_ex ..).mp (soundCtx (response r) ρ ctx)
  obtain ⟨recEq,ok⟩ := (sat_and ..).mp hw
  rw [uniqueRecord ρ hz recEq]
  exact ok

#print axioms guard
#print axioms answer
#print axioms response
#print axioms resolved

end LTF.H6.Time
