import LTF.CHOICE.TapeGeneral
import LTF.CHOICE.TapeSemantics
import LTF.EXPORT.SchemeCodes

/-! Build actual numeral tickets for the independent scheme. The
semantic direction used here identifies the existentially chosen value
with the required internal numeral, even for nonstandard indices. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.DESCENT
open LTF.B.FromTape.Source (embeddingCode)
variable {X : Type} {w : World M X} {m s : M}

def Ticket (w : World M X) (m x p : M) :=
  Certificate (nmRow m x p) ∧ WF p ∧ ∀ e, w.holds p e → w.SlotNumber e x m

theorem ticketDef (w : World M X) : Definable₄ (fun m x p (_ : M) => Ticket w m x p) := by
  unfold Definable₄ Ticket
  apply dp_and
  · unfold nmRow B.HeadCheck.three
    apply app₁ certificateDefinable
    repeat' first | apply dt_pair | apply dt_const | apply dt_var
  apply dp_and (app₁ RULES.NormImages.wfDefined (dt_var 2))
  apply dp_all
  exact dp_imp (app₂ w.defined (dt_var 3) (dt_var 0))
    (app₄ w.slotNumberDef (dt_var 0) (dt_var 2) (dt_var 1) (dt_const (num 0)))

theorem emptyTicket (k : w.NumberOps) (l : lt x (num 2)) :
    Ticket w (num 0) x (emptyCode x) := by
  refine ⟨Certificate.start (readyEmpty l),wfAllIntro _ (wfNegIntro (wfMemIntro _ _)),?_⟩
  intro e h
  apply (w.slotNumberEq k _ _ _).mpr
  apply k.ext
  intro z
  have n := (w.allAt (num 2) (notCode (memCode (num 2) x)) e).mp h z
  have off := (w.negAt (memCode (num 2) x) _).mp n
  have no : ¬ w.mem z (w.value e x) := by
    intro m
    apply off
    apply (w.memAt (num 2) x _).mpr
    rw [w.here,w.other _ _ (neHigh l)]
    exact m
  exact iff_of_false no (k.first z)

theorem succWF (y x : M) : WF (succCode y x) :=
  wfAllIntro _ (Code.wfEquiv (wfMemIntro _ _)
    (wfImpIntro (wfNegIntro (wfMemIntro _ _)) (wfEqIntro _ _)))

theorem nextTicket (k : w.NumberOps) (l : lt x (num 2)) (r : lt y (num 2))
    (xy : add x y = num 1) (ne : x ≠ y) (a : Ticket w m y p) :
    Ticket w (S m) x (nextCode y x p) := by
  refine ⟨a.1.one (fun _ h => readyNext l xy h),Code.wfSome _ (wfAnd a.2.1 (succWF y x)),?_⟩
  intro e h
  obtain ⟨z,t⟩ := (w.someAt y (andCode p (succCode y x)) e).mp h
  obtain ⟨hz,succ⟩ := (w.conjAt p (succCode y x) _).mp t
  have same := (w.slotNumberEq k _ _ _).mp (a.2.2 _ hz)
  rw [w.here] at same
  subst z
  apply (w.slotNumberEq k _ _ _).mpr
  apply k.ext
  intro v
  let left := memCode (num 2) x
  let right := arrow (notCode (memCode (num 2) y)) (eqCode (num 2) y)
  have b := (w.allAt (num 2) (Code.equiv left right) _).mp succ v
  have g := (w.equivAt left right _).mp b
  let u := w.put (w.put e y (k.number m)) (num 2) v
  change w.holds (Code.member (num 2) x) u ↔
    w.holds (Code.arrow (H6.Choice.negCode (Code.member (num 2) y))
      (Code.equal (num 2) y)) u at g
  unfold u at g
  rw [w.memAt,w.impAt,w.negAt,w.memAt,w.eqAt,w.here,w.other _ _ (neHigh l),
    w.other _ _ (neHigh r),w.here,w.other _ _ ne] at g
  rw [g,k.increase m v]
  exact ⟨fun f => (Classical.em _).imp id f,fun h n => h.resolve_left n⟩

theorem tickets (k : w.NumberOps) (m : M) :
    ∃ p q, Ticket w m (num 0) p ∧ Ticket w m (num 1) q := by
  let P := fun m => ∃ p q, Ticket w m (num 0) p ∧ Ticket w m (num 1) q
  have d : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    exact dp_and (app₄ (ticketDef w) (dt_var 2) (dt_const (num 0))
      (dt_var 1) (dt_const (num 0))) (app₄ (ticketDef w) (dt_var 2)
      (dt_const (num 1)) (dt_var 0) (dt_const (num 0)))
  have lt12 : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  apply induction_on m d
  · exact ⟨_,_,emptyTicket k zero_lt_two,emptyTicket k lt12⟩
  rintro i ⟨p,q,l,r⟩
  exact ⟨_,_,nextTicket k zero_lt_two lt12 (zero_add _) Code.zeroOne r,
    nextTicket k lt12 zero_lt_two (add_zero _) Code.oneZero l⟩

theorem embeddingWF : WF (embeddingCode : M) := by
  rw [EXPORT.SchemeCode.embedding_num]
  exact wfNumeral _

theorem instanceWF (g : WF p) : WF (exAnd (num 0) p embeddingCode) :=
  Code.wfSome _ (wfAnd g embeddingWF)

theorem instanceBuilt (h : Ticket w m (num 0) p) : Built (exAnd (num 0) p embeddingCode) := by
  apply buildWith (formed (instanceWF h.2.1)) h.1
  intro P n f t
  apply readyScheme t f
  rw [EXPORT.SchemeCode.embedding_num]
  exact EXPORT.SchemeCode.equation p

theorem instances (hs : Consistent s) (k : (table hs).raw.NumberOps) (d : M) :
    Tape.Instances (table hs).raw k d := by
  intro m _ e
  obtain ⟨p,_,t,_⟩ := tickets k m
  let W := (table hs).raw
  have pos := valid hs (instanceWF t.2.1) (instanceBuilt t) e
  obtain ⟨z,u⟩ := (W.someAt (num 0) (andCode p embeddingCode) e).mp pos
  obtain ⟨a,b⟩ := (W.conjAt p embeddingCode _).mp u
  have eq := (W.slotNumberEq k _ _ _).mp (t.2.2 _ a)
  rw [W.here] at eq
  subst z
  exact b

#print axioms instanceBuilt
#print axioms instances
end LTF.CHOICE.Henkin
