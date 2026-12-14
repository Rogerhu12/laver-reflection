import LTF.TOP3.SyntaxRoute
import LTF.TOP3.CommandFault

/-! The selected context itself supplies an occurrence of the
embedding singleton on the original host tape. Its fixed matrix
provides a lower bound independent of the arithmetic output. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {m c d : M}

private theorem first {x y z : M} (h : x = pair y z) : lt y x := by
  rw [h]
  exact fst_lt_pair ..

private theorem second {x y z : M} (h : x = pair y z) : lt z x := by
  rw [h]
  exact snd_lt_pair ..

theorem bodyLow {e : B.Unary} (t : Runs (B.Raw.instanceCode e) m c) :
    lt (num e.body.code) c := by
  obtain ⟨a,b,_,hb,ec⟩ := runPair t
  obtain ⟨d,e',hd,_,eb⟩ := runPair hb
  obtain ⟨f,g,_,hg,ed⟩ := runPair hd
  obtain ⟨i,j,_,hj,eg⟩ := runPair hg
  obtain ⟨k,l,hk,_,ej⟩ := runPair hj
  obtain ⟨o,p,_,hp,ek⟩ := runPair hk
  obtain ⟨x,q,_,hq,ep⟩ := runPair hp
  obtain ⟨s,u,hs,_,eq⟩ := runPair hq
  obtain ⟨v,w,_,hw,es⟩ := runPair hs
  obtain ⟨y,z,hy,_,ew⟩ := runPair hw
  have l := first ew
  rw [runLit hy] at l
  exact lt_trans l (lt_trans (second es) (lt_trans (first eq)
    (lt_trans (second ep) (lt_trans (second ek) (lt_trans (first ej)
      (lt_trans (second eg) (lt_trans (second ed) (lt_trans (first eb) (second ec)))))))))

theorem embeddingPeak (hit : Wire.Occurs d c (one 8 m))
    (ok : Checked (singleton c (one 8 m)) c) : le (num 9) (peak d) := by
  have price := le_trans (checkedPrice ok) (belowHost hit)
  have small := below (a := c) (le_refl _) (below price (peakBound d))
  have size := route.heightBound (lt_trans (bodyLow (instanceRun ok)) small)
  have large := lt_succ.mp size
  apply le_of_not_lt
  intro h
  rw [numeral 8] at h
  have t := Wire.plusMono (lt_succ.mp h) (lt_succ.mp h)
  rw [← num_add] at t
  exact not_lt_of_le (le_trans large t) (num_lt.mpr (by decide))

theorem selectedPeak {σ : Fin 8 → M} (sel : SatCtx σ H6.Pieces.selected) :
    le (num 9) (peak (σ 5)) := by
  let ρ : Fin 6 → M := fun i => σ i.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split] at sel
  obtain ⟨_,c,_,ok,hit⟩ := (High.selected_iff ρ _ _).mp sel
  exact embeddingPeak (d := σ 5) (m := σ 0) (c := c) hit ok

#print axioms bodyLow
#print axioms embeddingPeak
#print axioms selectedPeak
end LTF.TOP3.Command.Syntax
