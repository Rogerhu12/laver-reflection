import LTF.C.GuardedGeometry

/-! Establish interpolation before requiring closure of the table.
Only the carrier, an actual right factor and its coordinate relation
are used. This lets the same interpolation witnesses prove closure
and strict descent, without a circular dependence on totality. -/
namespace LTF.C.Hilbert.C2.Geometry.Before
open Formula
open Stage (elt)
open CommonRank (coords)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def factor := conj (elt 115) (coords 115)
def input := conj carrierData (ex 115 factor)
def body := conj input (conj Height.source (conj representative
  (conj Height.ordinalData (conj lifted samePiece))))
def needed := all 1 (all 3 (imp Height.source (Height.block Height.names body)))

def laws : Rule input HeightFibres.laws := by
  have h : Seq [input] input := Seq.top
  have r := (Seq.mp.liftTree rank).mp h.first
  have a := (Seq.mp.liftTree RankFamily.cuts).mp r
  have d : Seq [input] HeightFibres.cuts := by
    apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide)
    have x : Seq [factor,input] factor := Seq.top
    exact a.weak.mp x.second
  have t := (Seq.mp.liftTree allValues).mp h.first.first.second
  exact (Seq.pair h.first.second.second.first (Seq.pair d t)).intro.proof

def forget : Rule ticket input := by
  have t : Seq [ticket] ticket := Seq.top
  have d : Seq [ticket] (ex 115 factor) := by
    apply Seq.obtainEx t.second _ (fresh (by decide +kernel)) (by decide +kernel)
    have h : Seq [RankColumns.selected,ticket] RankColumns.selected := Seq.top
    exact Seq.witness 115 (Seq.pair h.first h.second.second)
  exact (Seq.pair t.first.first.first d).intro.proof

def laterAgree (a : Rule body Height.compatible) : Rule interpolationBody Height.compatible := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have d := Seq.pair ((Seq.mp.liftTree forget).mp h.first) h.second
  exact ((Seq.mp.liftTree a).mp d).intro.proof

private def restrictBody (a : Rule body Height.compatible) : Rule body HeightFibres.raw := by
  have h : Seq [body] body := Seq.top
  have y := h.second.second
  have v := (Seq.mp.liftTree a).mp h
  exact (Seq.pair y.second.first (Seq.pair y.first (Seq.pair y.second.second.first v))).intro.proof

def early (p : Rule input needed) (a : Rule body Height.compatible) :
    Rule input Height.interpolation := by
  have t : Seq [input] HeightFibres.laws := ⟨laws⟩
  have h : Seq [input] needed := ⟨p⟩
  have d := DirectRules.underAll 1 (DirectRules.underAll 3
    (under Height.source (liftBlock (restrictBody a) Height.names)))
  exact (((Seq.mp.liftTree HeightFibres.interpolate).mp t).mp ((Seq.mp.liftTree d).mp h)).intro.proof

def later (p : Rule input needed) : Rule ticket request := by
  let Γ := [Height.source,ticket]
  have t : Seq Γ ticket := Seq.top.weak
  have h := (Seq.mp.liftTree p).mp ((Seq.mp.liftTree forget).mp t)
  have b : Seq (body::Γ) body := Seq.top
  have r : Seq (body::Γ) interpolationBody := Seq.pair t.weak b.second
  have w : Seq (body::Γ) (Height.block Height.names interpolationBody) :=
    Seq.witness Height.F (Seq.witness Height.small (Seq.witness Height.i (Seq.witness Height.j
      (Seq.witness Height.V (Seq.witness Height.K (Seq.witness Height.B r))))))
  have x := (Height.unpack Height.names w (by decide +kernel)).intro.mp (h.spec.spec.mp Seq.top)
  have y := Seq.gen 3 x.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 y (fresh (by decide +kernel))).intro.proof

#print axioms early
#print axioms later
#print axioms laterAgree
end LTF.C.Hilbert.C2.Geometry.Before
