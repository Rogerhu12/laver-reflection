import LTF.B.FromTape.FixedZF
import LTF.B.FromTape.Span
import LTF.B.FromTape.AlphaNumeric
import LTF.B.FromTape.ZFAx
import LTF.B.FromTape.Absence
import LTF.B.FromTape.Replace

/-! Only compare the templates which differ. In each case we first
check the actual implementation axiom, then use a local implication.
The statement for E retains the very same internal numeral index m. -/
namespace LTF.B.FromTape
open LTF.A.Model HeadCheck
open Source (impS exS andS embeddingCode separation replacement)
open Raw.ZACode (closeA)
variable {M : Type} [Ops M] {B c l m q u p o : M}

variable [IsPA M]

theorem numeralRules : Numerals.Rules (Implies (M := M)) where
  zero0 := ⟨Syntax.code _,Syntax.empty _,AlphaNumeric.zero0⟩
  zero1 := ⟨Syntax.code _,Syntax.empty _,AlphaNumeric.zero1⟩
  step0 b a hyp :=
    Implies.joinBinder 1 hyp
      (show Implies (num (succAt 1 0).code) (Source.succAt (num 1) (num 0) : M) from
        ⟨Syntax.code _,Syntax.successor _ _,AlphaNumeric.succ10⟩)
  step1 b a hyp :=
    Implies.joinBinder 0 hyp
      (show Implies (num (succAt 0 1).code) (Source.succAt (num 0) (num 1) : M) from
        ⟨Syntax.code _,Syntax.successor _ _,AlphaNumeric.succ01⟩)

/-- All numeral levels are handled uniformly. The body proof is a
single open implication, independent of m and of the numeral tape. -/
theorem instanceLink {a : M} (ok : Source.Checked B c l)
    (body : Implies (num embedding.body.code : M) embeddingCode)
    (digit : H.Seen B c l 4 [m,num 0,a]) :
    ∃ u, Runs (Raw.instanceCode embedding) m u ∧
      Implies u (exS (num 0) (andS a embeddingCode)) := by
  obtain ⟨b,hb,ab⟩ := Numerals.emit derives_def numeralRules ok digit
  exact ⟨Numerals.goal b,hb,Implies.joinBinder 0 ab body⟩

theorem sideConditions (ok : Source.Checked B c l) : Side B c l where
  free _ _ known h := Absence.free ok known h
  replace _ _ _ _ known h := ⟨Absence.safe ok known h,Replacement.sub ok known h⟩

theorem liftAx (orig : Scan.Ax o u) (wf : Scan.WF u) (goal : Scan.WF q) (link : Link u q)
    (hp : Scan.Valid p) : Adds p q := by
  obtain ⟨t,⟨ht,hu,keep⟩,_⟩ := Scan.ax hp wf orig
  obtain ⟨s,hs,hi,keep'⟩ := link t ht
  obtain ⟨d,⟨hd,hq,keep''⟩,pr⟩ := Scan.mp hs goal (keep' u hu) hi
  exact ⟨d,⟨hd,hq,fun y hy => keep'' y (keep' y (keep y hy))⟩,pr⟩

/-- The origin tag is 8, with the index from the independent digit. -/
theorem schemeAx (emit : Runs (Raw.instanceCode embedding) m u) :
    Scan.Ax (one 8 m) u := by
  have arg := Scan.idRun (pair (one 8 m) u)
  have idx := Scan.hdRun (Scan.tlRun (Scan.hdRun arg))
  unfold Scan.Ax Raw.ax
  exact Scan.eitherRight (Scan.eitherRight (Scan.bothRun
    (Scan.eqRun (Scan.hdRun arg) (Logical.one 8 idx))
    (Scan.eqRun (Scan.tlRun arg) (Scan.compRun idx emit))))

theorem axiomStepsWhen (ok : Source.Checked B c l)
    (body : ∀ m a, H.Seen B c l 4 [m,num 0,a] →
      Implies (num embedding.body.code : M) embeddingCode) :
    AxiomSteps B c l where
  zf i hi q known source p hp := by
    have goal := WellFormed.transfer ok known
    rcases source with fixed | ⟨a,h,wf,cl⟩
    · exact FixedZF.fixed fixed goal hp
    · have mem := Source.earlier hi wf
      obtain ⟨b,span,equiv⟩ := Pad.align ok mem
      rcases cl with sep | repl
      · obtain ⟨ka,close⟩ := reclose (p := p) ok (Source.earlier hi sep) known
        have d := deriveSep equiv.1.1 span hp
        exact close (Link.finish (Pad.Both.sep h equiv).1.2.2 d (WellFormed.transfer ok ka))
      · obtain ⟨ka,close⟩ := reclose (p := p) ok (Source.earlier hi repl) known
        have d := deriveRepl equiv.1.1 span hp
        exact close (Link.finish (Pad.Both.repl h equiv).1.2.2 d (WellFormed.transfer ok ka))
  scheme i hi m a digit known p hp := by
    have mem := Source.earlier hi digit
    obtain ⟨u,emit,hw,_,link⟩ := instanceLink ok (body m a mem) mem
    exact liftAx (schemeAx emit) (WellFormed.fromForm hw)
      (WellFormed.transfer ok known) link hp

theorem axiomSteps (ok : Source.Checked B c l)
    (body : Implies (num embedding.body.code : M) embeddingCode) : AxiomSteps B c l :=
  axiomStepsWhen ok (fun _ _ _ => body)

end LTF.B.FromTape
