import LTF.TOP3.Matrix
import LTF.TOP3.History

/-! T3-R. Read the hidden labels chosen by the arithmetic formula itself,
including one language and both tables at the same internal width. -/
namespace LTF.TOP3.Reading
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (atUn pop)
open LTF.D.Internal.Supply (hide)
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
variable {M : Type} [Ops M] {α : Type} {r : α → α → Prop}
  {a : I.Levels} {ρ : Fin 8 → M} (R : Reading a ρ r)

theorem ofRun (σ : Fin 14 → M) (θ : Nat → α) (base : Rows.env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (run : sat σ (hide 14 4 (Top.run a))) :
    Critical.Sem r (θ 0) (θ 1) (θ 5) := by
  simp only [hide,sat_ex] at run
  obtain ⟨d,g,o,u,w⟩ := run
  let τ := ext u (ext o (ext g (ext d σ)))
  have old : Rows.env 10 τ = ρ := base
  change sat τ (Top.run a) at w
  simp only [Top.run,sat_and] at w
  obtain ⟨types,suc,graph,zero,start,first,steps⟩ := w
  simp only [Top.typedRun,sat_and,atUn 10,old] at types
  obtain ⟨D,hd⟩ := (R.typed d).mp types.1
  obtain ⟨f,hg⟩ := (R.typed g).mp types.2.1
  obtain ⟨z,ho⟩ := (R.typed o).mp types.2.2.1
  obtain ⟨b,hu⟩ := (R.typed u).mp types.2.2.2
  let η := snoc 9 (snoc 8 (snoc 7 (snoc 6 θ D) f) z) b
  have h : ∀ i, R.link (τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend (R.extend names hd) hg) ho) hu
  have read (p : Scoped 10) : sat τ (Top.part a 10 p) ↔ B.Fm.Holds r η p.body :=
    R.part p τ η old h
  have sd := (read (B.ArithGraph.successor 0 6)).mp suc
  have mg := (read (mapsTo 7 6 1)).mp graph
  have zn := (read (B.ArithGraph.numeral 0 8)).mp zero
  have ep := (read (entry 7 8 9)).mp start
  have fm := (read (firstMoved 5 1 9)).mp first
  rw [holds_successor] at sd
  rw [H6.FiniteGraph.holds_maps] at mg
  rw [holds_numeral] at zn
  rw [holds_entry] at ep
  rw [Critical.holds_first] at fm
  refine ⟨D,f,z,b,sd,mg,zn,ep,fm,?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := R.onto x
  have all := R.extend h hc
  have below := (R.member (j := 11) (ext c τ) 0 10 old hc (all 0)).mpr hx
  rw [Top.iteration,sat] at steps
  have step := steps c
  rw [sat,atUn 11,pop 10,old,sat] at step
  have p := (R.part (iterateAt 7 5 10 (m := 11))
    (ext c τ) (snoc 10 η x) old all).mp (step ((R.typed c).mpr ⟨x,hc⟩) below)
  rw [Critical.holds_step] at p
  exact p

theorem ofTransfer (σ : Fin 14 → M) (θ : Nat → α) (base : Rows.env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (yes : sat σ (Top.transfer a)) :
    Matrix.Widths r (θ 5) (θ 3) (θ 4) := by
  intro n hn
  obtain ⟨x,hx⟩ := R.onto n
  have labels := R.extend names hx
  have w : sat (ext x σ) (Top.width a) := by
    rw [Top.width,sat_and,atUn 7,pop 6,base]
    refine ⟨(R.typed x).mpr ⟨n,hx⟩,?_⟩
    apply (R.part (natural 6 (m := 7)) (ext x σ) (snoc 6 θ n) base labels).mpr
    apply (holds_natural ..).mpr
    exact hn
  rw [Top.transfer,sat] at yes
  have p := yes x
  rw [sat] at p
  have t := p w
  simp only [hide,sat_ex] at t
  obtain ⟨f,u,v,p⟩ := t
  let τ := ext v (ext u (ext f (ext x σ)))
  have old : Rows.env 10 τ = ρ := base
  change sat τ (Top.tables a) at p
  simp only [Top.tables,sat_and] at p
  obtain ⟨types,lang,left,right,same⟩ := p
  simp only [Top.typedTables,sat_and,atUn 10,old] at types
  obtain ⟨F,hf⟩ := (R.typed f).mp types.1
  obtain ⟨S,hu⟩ := (R.typed u).mp types.2.1
  obtain ⟨T,hv⟩ := (R.typed v).mp types.2.2
  let η := snoc 9 (snoc 8 (snoc 7 (snoc 6 θ n) F) S) T
  have h : ∀ i, R.link (τ (index 10 i)) (η i) :=
    R.extend (R.extend (R.extend labels hf) hu) hv
  have read (p : Scoped 10) : sat τ (Top.part a 10 p) ↔ B.Fm.Holds r η p.body :=
    R.part p τ η old h
  have lang' := (read (language 6 7)).mp lang
  have left' := (read (tarski 6 3 7 8)).mp left
  have right' := (read (tarski 6 4 7 9)).mp right
  have same' := (read (agreement 5 6 3 4 7 8 9)).mp same
  rw [TOP2.holds_language] at lang'
  rw [TOP2.holds_tarski] at left' right'
  rw [H6.Atomic.holds_agreement] at same'
  exact ⟨F,S,T,lang',left',right',same'⟩

theorem fields (σ : Fin 14 → M) (θ : Nat → α) (base : Rows.env 6 σ = ρ)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i))
    (body : sat σ (Top.body a)) :
    Matrix.Fields r (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) := by
  simp only [Top.body,sat_and] at body
  obtain ⟨_,_,_,nk,ll,rr,ab,ord,s,t,m,tr,run⟩ := body
  have read (p : Scoped 6) : sat σ (Top.part a 6 p) ↔ B.Fm.Holds r θ p.body :=
    R.part p σ θ base names
  have n := (read (natural 0)).mp nk
  have l := (read (limit 1)).mp ll
  have u := (read (limit 2)).mp rr
  have w := (read (aboveOmega 1)).mp ab
  have v := (read (rankStage 1 3)).mp s
  have z := (read (rankStage 2 4)).mp t
  have g := (read (mapsTo 5 3 4)).mp m
  rw [holds_natural] at n
  rw [TOP2.holds_limit] at l u
  rw [H6.Rank.aboveAt] at w
  rw [H6.Rank.stageAt] at v z
  rw [H6.FiniteGraph.holds_maps] at g
  have o := (R.member (j := 6) σ 4 3 base (names 1) (names 2)).mp ord
  exact ⟨n,l,u,w,o,v,z,g,R.ofTransfer σ θ base names tr,R.ofRun σ θ base names run⟩

/-- The history names and the matrix use exactly the labels selected by
the six arithmetic quantifiers. No external standardness of slot K is used. -/
theorem unpack (body : sat ρ (hide 8 6 (Top.body a))) :
    ∃ (σ : Fin 14 → M) (θ : Nat → α), Rows.env 6 σ = ρ ∧
      (∀ i, R.link (σ (index 6 i)) (θ i)) ∧
      sat σ (Rows.un 6 a.raw 1) ∧ sat σ (Top.name a) ∧
      Matrix.Fields r (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) := by
  simp only [hide,sat_ex] at body
  obtain ⟨K,l,t,V,W,e,h⟩ := body
  let σ := ext e (ext W (ext V (ext t (ext l (ext K ρ)))))
  have base : Rows.env 6 σ = ρ := rfl
  change sat σ (Top.body a) at h
  have args := h
  simp only [Top.body,sat_and] at args
  obtain ⟨dom,raw,hist,_⟩ := args
  obtain ⟨θ,links⟩ := TOP2.Interface.labels σ R dom
  exact ⟨σ,θ,base,links,raw,hist,R.fields σ θ base links h⟩

variable [IsPA M]

theorem decode (body : sat ρ (hide 8 6 (Top.body a))) :
    ∃ (h : M) (θ : Nat → α), R.History h (ρ 0) (θ 0) ∧
      B.Fm.Holds r θ B.embedding.body := by
  obtain ⟨σ,θ,base,names,_,name,holds⟩ := R.unpack body
  obtain ⟨h,hist⟩ := R.ofName σ base (K := θ 0) (names 0) name
  have eq : σ 6 = ρ 0 := congrFun base 0
  rw [eq] at hist
  exact ⟨h,θ,hist,Matrix.holdsOfFields (θ := θ) holds⟩

#print axioms decode
#print axioms ofRun
#print axioms ofTransfer
#print axioms fields
#print axioms unpack
end LTF.TOP3.Reading
