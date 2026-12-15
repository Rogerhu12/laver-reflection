import LTF.TOP3.Unpack
import LTF.TOP3.Boundary

/-! T3-R. Put the witnesses back in the fixed arithmetic order. A raw
representative is required exactly for W. A list code ending at a name
of K is required independently of the object-language run graph. -/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn pop)
open LTF.D.Internal.Supply (hide)
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
variable {M : Type} [Ops M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} (R : Reading a ρ r)

theorem transferAt (σ : Fin 14 → M) (θ : Nat → α) (base : Rows.env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (w : Matrix.Widths r (θ 5) (θ 3) (θ 4)) :
    sat σ (Top.transfer a) := by
  rw [Top.transfer,sat]
  intro x
  rw [sat]
  intro width
  rw [Top.width,sat_and,atUn 7,pop 6,base] at width
  obtain ⟨n,hx⟩ := (R.typed x).mp width.1
  have labels := R.extend names hx
  have nat := (R.part (natural 6 (m := 7)) (ext x σ) (snoc 6 θ n) base labels).mp width.2
  rw [holds_natural] at nat
  obtain ⟨F,S,T,lang,left,right,same⟩ := w n nat
  obtain ⟨f,hf⟩ := R.onto F
  obtain ⟨u,hu⟩ := R.onto S
  obtain ⟨v,hv⟩ := R.onto T
  let τ := ext v (ext u (ext f (ext x σ)))
  let η := snoc 9 (snoc 8 (snoc 7 (snoc 6 θ n) F) S) T
  have old : Rows.env 10 τ = ρ := base
  have h : ∀ i, R.link (τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend labels hf) hu) hv
  have read (p : Scoped 10) : sat τ (Top.part a 10 p) ↔ B.Fm.Holds r η p.body :=
    R.part p τ η old h
  simp only [hide,sat_ex]
  refine ⟨f,u,v,?_⟩
  change sat τ (Top.tables a)
  simp only [Top.tables,sat_and]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Top.typedTables,sat_and,atUn 10,old]
    exact ⟨(R.typed f).mpr ⟨F,hf⟩,(R.typed u).mpr ⟨S,hu⟩,(R.typed v).mpr ⟨T,hv⟩⟩
  · apply (read (language 6 7)).mpr
    rw [TOP2.holds_language]
    exact lang
  · apply (read (tarski 6 3 7 8)).mpr
    rw [TOP2.holds_tarski]
    exact left
  · apply (read (tarski 6 4 7 9)).mpr
    rw [TOP2.holds_tarski]
    exact right
  · apply (read (agreement 5 6 3 4 7 8 9)).mpr
    rw [H6.Atomic.holds_agreement]
    exact same

theorem bodyAt (σ : Fin 14 → M) (θ : Nat → α) (base : Rows.env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (raw : sat σ (Rows.un 6 a.raw 1)) (name : sat σ (Top.name a))
    (f : Matrix.Fields r (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5)) :
    sat σ (Top.body a) := by
  have read (p : Scoped 6) : sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ base names
  simp only [Top.body,sat_and]
  refine ⟨?_,raw,name,?_,?_,?_,?_,?_,?_,?_,?_,R.transferAt σ θ base names f.widths,
    R.runAt σ θ base names f.critical⟩
  · have label (i : Nat) := (R.typed _).mpr ⟨θ i,names i⟩
    simp only [Top.domain,sat_and,atUn 6,base]
    exact ⟨label 0,label 1,label 2,label 3,label 4,label 5⟩
  · apply (read (natural 0)).mpr
    rw [holds_natural]
    exact f.natural
  · apply (read (limit 1)).mpr
    rw [TOP2.holds_limit]
    exact f.left
  · apply (read (limit 2)).mpr
    rw [TOP2.holds_limit]
    exact f.right
  · apply (read (aboveOmega 1)).mpr
    rw [H6.Rank.aboveAt]
    exact f.above
  · exact (R.member (j := 6) σ 4 3 base (names 1) (names 2)).mpr f.order
  · apply (read (rankStage 1 3)).mpr
    rw [H6.Rank.stageAt]
    exact f.source
  · apply (read (rankStage 2 4)).mpr
    rw [H6.Rank.stageAt]
    exact f.target
  · apply (read (mapsTo 5 3 4)).mpr
    rw [H6.FiniteGraph.holds_maps]
    exact f.maps


variable [IsPA M]

/-- Both directions preserve the terminal index in the arithmetic model.
The backward direction selects the representative from the list itself. -/
theorem hide_iff :
    sat ρ (hide 8 6 (Top.body a)) ↔
      ∃ (h : M) (K l t V W e : α), R.History h (ρ 0) K ∧ R.Boundary W ∧
        Matrix.Fields r K l t V W e := by
  constructor
  · intro body
    obtain ⟨σ,θ,base,names,raw,name,f⟩ := R.unpack body
    obtain ⟨h,hist⟩ := R.ofName σ base (K := θ 0) (names 0) name
    have eq : σ 6 = ρ 0 := congrFun base 0
    rw [eq] at hist
    rw [atUn 6,base] at raw
    exact ⟨h,θ 0,θ 1,θ 2,θ 3,θ 4,θ 5,hist,⟨σ 1,names 4,raw⟩,f⟩
  · rintro ⟨h,K,l,t,V,W,e,hist,⟨w,hw,raw⟩,f⟩
    obtain ⟨k,hk,link⟩ := hist.last
    obtain ⟨b,hb⟩ := R.onto l
    obtain ⟨c,hc⟩ := R.onto t
    obtain ⟨v,hv⟩ := R.onto V
    obtain ⟨d,hd⟩ := R.onto e
    let σ := ext d (ext w (ext v (ext c (ext b (ext k ρ)))))
    let θ := snoc 5 (snoc 4 (snoc 3 (snoc 2 (snoc 1 (fun _ => K) l) t) V) W) e
    have base : Rows.env 6 σ = ρ := rfl
    have start : ∀ i, R.link (ext k ρ (index 1 i)) ((fun _ : Nat => K) i) := by
      intro i
      have eq : index 1 i = 0 := by
        apply Fin.ext
        change 1 - 1 - i = 0
        omega
      rw [eq]
      exact link
    have labels : ∀ i, R.link (σ (index 6 i)) (θ i) :=
      R.extend (R.extend (R.extend (R.extend (R.extend (j := 1) (σ := ext k ρ) (θ := fun _ => K) start hb) hc) hv) hw) hd
    have row : sat σ (Rows.un 6 a.raw 1) := by
      rw [atUn 6,base]
      exact raw
    have name := (R.name_iff σ base (K := K) link).mpr ⟨h,hk,hist⟩
    simp only [hide,sat_ex]
    exact ⟨k,b,c,v,w,d,R.bodyAt σ θ base labels row name f⟩

#print axioms transferAt
#print axioms bodyAt
#print axioms hide_iff
end LTF.TOP3.Reading
