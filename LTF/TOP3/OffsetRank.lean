import LTF.TOP3.OffsetReflect
import LTF.TOP3.StageOmega

/-!
# Rank stages on the two specified quotient objects

Four fixed formulas control witnesses. One reflects existence at a
prescribed index, two ask for an ordinal and its stage bounding a
parameter by inclusion or by membership, and the last identifies the
natural numbers. The two graph witnesses are constructed by separation.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.B.ArithGraph
open LTF.TOP3.Stage (Omega ContainsOmega)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}

def atOrdinal : Scoped 3 := B.EmbeddingFormula.rankStage 0 1

def bounding : Scoped 3 :=
  conj (B.EmbeddingFormula.ordinal 1)
    (conj (B.EmbeddingFormula.rankStage 1 2) (B.EmbeddingFormula.subset 0 2))

theorem readAtOrdinal : LTF.B.Fm.Holds r θ atOrdinal.body ↔ H6.Rank.Stage r (θ 0) (θ 1) :=
  H6.Rank.stageAt (m := 3) (s := θ) 0 1

theorem readBounding : LTF.B.Fm.Holds r θ bounding.body ↔
    G.Ordinal r (θ 1) ∧ H6.Rank.Stage r (θ 1) (θ 2) ∧ H6.Rank.SubsetOf r (θ 0) (θ 2) := by
  rw [bounding,holds_conj,TOP2.holds_ordinal,holds_conj,H6.Rank.stageAt,H6.Rank.subsetAt]
  <;> rfl

def shelter : Scoped 3 :=
  conj (B.EmbeddingFormula.ordinal 1)
    (conj (B.EmbeddingFormula.rankStage 1 2) (mem 0 2))

def naturals : Scoped 3 :=
  conj (B.EmbeddingFormula.ordinal 1)
    (univ (equivF (mem (fresh 3) (u (1 : Fin 3))) (natural (fresh 3))))

theorem readShelter : LTF.B.Fm.Holds r θ shelter.body ↔
    G.Ordinal r (θ 1) ∧ H6.Rank.Stage r (θ 1) (θ 2) ∧ r (θ 0) (θ 2) := by
  rw [shelter,holds_conj,TOP2.holds_ordinal,holds_conj,H6.Rank.stageAt,holds_mem]
  <;> rfl

theorem readNaturals : LTF.B.Fm.Holds r θ naturals.body ↔ Omega r (θ 1) := by
  simp only [naturals,holds_conj,TOP2.holds_ordinal,holds_univ,
    holds_equiv,holds_mem,holds_natural,read_new,read_old,Omega]
  <;> rfl

theorem inStage {U : α}
    (atI : Responds r U atOrdinal.body)
    (sub : Responds r U bounding.body)
    (mem : Responds r U shelter.body) : Stage.Tests r U := by
  constructor
  · rintro j hj ⟨Y,s⟩
    obtain ⟨X,Z,hx,_,h⟩ := atI j hj
      ⟨Y,Y,(readAtOrdinal (θ := triple j Y Y)).mpr s⟩
    exact ⟨X,hx,readAtOrdinal.mp h⟩
  · rintro x hx ⟨j,Y,o,s,m⟩
    obtain ⟨k,Z,hk,hz,h⟩ := sub x hx
      ⟨j,Y,(readBounding (θ := triple x j Y)).mpr ⟨o,s,m⟩⟩
    exact ⟨k,Z,hk,hz,readBounding.mp h⟩
  · rintro x hx ⟨j,Y,o,s,m⟩
    obtain ⟨k,Z,hk,hz,h⟩ := mem x hx
      ⟨j,Y,(readShelter (θ := triple x j Y)).mpr ⟨o,s,m⟩⟩
    exact ⟨k,Z,hk,hz,readShelter.mp h⟩

theorem inOmega {U : α} (nonempty : ∃ x, r x U)
    (omega : ∃ w, Omega r w) (read : Responds r U naturals.body) :
    ContainsOmega r U := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨w,hw⟩ := omega
  obtain ⟨k,Z,hk,_,h⟩ := read x hx
    ⟨w,w,(readNaturals (θ := triple x w w)).mpr hw⟩
  exact ⟨k,hk,readNaturals.mp h⟩

variable {M : Type} [Ops M] {a : I.Levels} {ρ : Fin 8 → M} {t : M}
  (A : Family M)

structure RankTests (t : M) : Prop where
  specific : A.Checks t atOrdinal.body
  bounds : A.Checks t bounding.body
  stages : A.Checks t shelter.body
  numbers : A.Checks t naturals.body

variable {A} [IsPA M] {L : G.Level (A.rel t)} {R : Reading a ρ L.mem}

theorem Filters.closed (F : A.Filters t) (D : A.Presents L R) {i : M}
    (it : le i t) {U : L.World}
    (row : ∀ X, L.mem X U ↔ ∃ b, A.cut i b ∧ R.link b X) :
    G.Closed L.mem U := by
  intro X xu Y yx
  obtain ⟨b,lo,n⟩ := (row X).mp xu
  obtain ⟨v,tag⟩ := R.onto Y
  obtain ⟨w,mem,name⟩ := (R.mem tag n).mpr yx
  have bt := (A.embed F.rise it (le_refl t) ⟨b,lo⟩).property
  exact (row Y).mpr ⟨w,A.downAt F.down it w b lo ((D.edgeAt b bt w).mp mem),name⟩

theorem RankTests.identifyAt (C : A.RankTests t) (D : A.Presents L R) (F : A.Filters t)
    (cuts : Stage.Cuts L.mem) (reg : Stage.Minimal L.mem) (rows : G.Rows L.mem)
    {i j : M} (one : le (S (num 0)) i) (it : le i t) (jt : le j t)
    {V W : L.World}
    (left : ∀ X, L.mem X V ↔ ∃ b, A.cut i b ∧ R.link b X)
    (right : ∀ X, L.mem X W ↔ ∃ b, A.cut j b ∧ R.link b X)
    (edge : L.mem V W) (sv : Stage.Full L.mem V) (sw : Stage.Full L.mem W) :
    ∃ l u, G.Limit L.mem l ∧ G.Limit L.mem u ∧
      (∃ w, L.mem w l ∧ ∀ y, L.mem y w ↔ InOmega L.mem y) ∧ L.mem l u ∧
      H6.Rank.Stage L.mem l V ∧ H6.Rank.Stage L.mem u W := by
  have extn : ∀ {x y}, (∀ z, L.mem z x ↔ L.mem z y) → x = y :=
    fun {_ _} h => L.extensional h
  have cv := F.closed D it left
  have cw := F.closed D jt right
  have vs := inStage (C.specific.reflect D F.rise it left)
    (C.bounds.reflect D F.rise it left) (C.stages.reflect D F.rise it left)
  have ws := inStage (C.specific.reflect D F.rise jt right)
    (C.bounds.reflect D F.rise jt right) (C.stages.reflect D F.rise jt right)
  have ne : ∃ x, L.mem x V := by
    obtain ⟨b,old,h⟩ := F.start D
    exact ⟨h.obj R,(left _).mpr ⟨b,(A.embed F.rise one it ⟨b,old⟩).property,h.names R⟩⟩
  obtain ⟨l,cut,ll,src⟩ := Stage.identifyAt cuts reg extn rows cv sv vs ne
  obtain ⟨u,last,lu,dst⟩ := Stage.identifyAt cuts reg extn rows cw sw ws ⟨V,edge⟩
  have omega := Stage.fromLimitAt cuts reg extn ll
  obtain ⟨w,wv,ow,nat⟩ := inOmega ne omega (C.numbers.reflect D F.rise it left)
  have lw := Reading.underStage dst edge (fun x hx => ((cut x).mp hx).1)
  exact ⟨l,u,ll,lu,⟨w,(cut w).mpr ⟨wv,ow⟩,nat⟩,(last l).mpr ⟨lw,ll.1⟩,src,dst⟩

/- Keep the fixed syntax out of the level identification. In particular
the arguments of the two raw separation instances are explicit, so
elaboration does not have to recover them from closed axiom bodies. -/
private theorem rawRankRows {β : Type} {u : β → β → Prop} (K : G.Level u)
    (sep : ∀ p, B.Valid u (B.ZAx.sep p).form) : G.Rows K.mem :=
  TOP2.Quotient.rowsOfSeparation K (sep (TOP2.Quotient.Code.good (m := 1) 0).body)

private theorem rawRankMinimal {β : Type} {u : β → β → Prop} (K : G.Level u)
    (sep : ∀ p, B.Valid u (B.ZAx.sep p).form) : Stage.Minimal K.mem :=
  TOP2.Quotient.foundationOfSeparation K (sep (TOP2.Quotient.matrix (.mem 0 1)).body)

private theorem rawRankCuts {β : Type} {u : β → β → Prop} (K : G.Level u)
    (sep : ∀ p, B.Valid u (B.ZAx.sep p).form) : Stage.Cuts K.mem :=
  Stage.Cuts.ofAll (TOP2.Interface.supportOfRaw K sep).separation

theorem RankTests.identify (C : A.RankTests t) (D : A.Presents L R) (F : A.Filters t)
    (sep : ∀ p, B.Valid (A.rel t) (B.ZAx.sep p).form)
    {i j : M} (one : le (S (num 0)) i) (it : le i t) (jt : le j t)
    {V W : L.World}
    (left : ∀ X, L.mem X V ↔ ∃ b, A.cut i b ∧ R.link b X)
    (right : ∀ X, L.mem X W ↔ ∃ b, A.cut j b ∧ R.link b X)
    (edge : L.mem V W) (sv : Stage.Full L.mem V) (sw : Stage.Full L.mem W) :
    ∃ l u, G.Limit L.mem l ∧ G.Limit L.mem u ∧
      (∃ w, L.mem w l ∧ ∀ y, L.mem y w ↔ InOmega L.mem y) ∧ L.mem l u ∧
      H6.Rank.Stage L.mem l V ∧ H6.Rank.Stage L.mem u W := by
  exact C.identifyAt D F (rawRankCuts L sep) (rawRankMinimal L sep)
    (rawRankRows L sep) one it jt left right edge sv sw

#print axioms RankTests.identify
end LTF.TOP3.Offset.Family
