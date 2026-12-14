import LTF.H6.LiftTuple
import LTF.H6.TransferTest
import LTF.H6.Shift

/-! Realize the transported assignment quantifier at every internal
width and evaluate both original atomValue templates on it. -/
namespace LTF.H6.Atomic
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
open LTF.H6.FiniteGraph (Maps holds_maps)
variable {α : Type} {r₀ : α → α → Prop} {θ : Nat → α} {m : Nat}

def Values (r P : α → α → Prop) (s i j : α) :=
  ∃ x y, Entry r s i x ∧ Entry r s j y ∧ P x y

def SameAtoms (r : α → α → Prop) (n s t : α) :=
  ∀ i j, r i n ∧ r j n →
    (Values r Eq s i j ↔ Values r Eq t i j) ∧
    (Values r r s i j ↔ Values r r t i j)

def sameAtoms (n s t : Fin m) : Scoped m :=
  univ (univ (arr (conj (mem (u (fresh m)) (u₂ n)) (mem (fresh (m+1)) (u₂ n)))
    (conj
      (equivF (atomValue eq (u₂ s) (u (fresh m)) (fresh (m+1)))
        (atomValue eq (u₂ t) (u (fresh m)) (fresh (m+1))))
      (equivF (atomValue mem (u₂ s) (u (fresh m)) (fresh (m+1)))
        (atomValue mem (u₂ t) (u (fresh m)) (fresh (m+1)))))))

theorem holds_eqValue (s i j : Fin m) :
    Holds r₀ θ (atomValue eq s i j).body ↔ Values r₀ Eq (θ s) (θ i) (θ j) :=
  holds_value eq Eq (fun _ => holds_eq) s i j

theorem holds_memValue (s i j : Fin m) :
    Holds r₀ θ (atomValue mem s i j).body ↔ Values r₀ r₀ (θ s) (θ i) (θ j) :=
  holds_value mem r₀ (fun _ => holds_mem) s i j

theorem holds_same (n s t : Fin m) :
    Holds r₀ θ (sameAtoms n s t).body ↔ SameAtoms r₀ (θ n) (θ s) (θ t) := by
  simp only [sameAtoms,holds_univ,holds_arr,holds_conj,holds_mem,holds_equiv,
    holds_eqValue,holds_memValue,u₂,read_new,read_old,SameAtoms]

def EachTuple (r : α → α → Prop) (e n V W : α) :=
  ∀ s, Maps r s n V → ∃ t, Maps r t n W ∧ Transport r e n s t ∧ SameAtoms r n s t

def eachTuple (e n V W : Fin m) : Scoped m :=
  univ (arr (mapsTo (fresh m) (u n) (u V))
    (existsF (conj (mapsTo (fresh (m+1)) (u₂ n) (u₂ W))
      (conj (transports (u₂ e) (u₂ n) (u (fresh m)) (fresh (m+1)))
        (sameAtoms (u₂ n) (u (fresh m)) (fresh (m+1)))))))

theorem holds_each (e n V W : Fin m) :
    Holds r₀ θ (eachTuple e n V W).body ↔ EachTuple r₀ (θ e) (θ n) (θ V) (θ W) := by
  simp only [eachTuple,holds_univ,holds_arr,holds_maps,holds_ex,holds_conj,holds_transport,
    holds_same,u₂,read_new,read_old,EachTuple]

def atAllWidths (e V W : Fin m) : Scoped m :=
  univ (arr (natural (fresh m)) (eachTuple (u e) (fresh m) (u V) (u W)))

theorem holds_widths (e V W : Fin m) :
    Holds r₀ θ (atAllWidths e V W).body ↔
      ∀ n, InOmega r₀ n → EachTuple r₀ (θ e) n (θ V) (θ W) := by
  simp only [atAllWidths,holds_univ,holds_arr,holds_natural,holds_each,read_new,read_old]

theorem valuesAt {i j x y s : α} (P : α → α → Prop)
    (f : Single r₀ s) (a : Entry r₀ s i x) (b : Entry r₀ s j y) :
    Values r₀ P s i j ↔ P x y := by
  constructor
  · rintro ⟨z,w,g,l,p⟩
    rwa [f _ _ _ g a,f _ _ _ l b] at p
  · exact fun q => ⟨_,_,a,b,q⟩

variable {M : Type} [Ops M] [IsPA M] {h j : M} {e V W : Obj h}

theorem allTuples (eg : e.val = Names.graph j) (ev : V.val = Names.boundary j)
    (ew : W.val = Names.boundary (S j)) (n : M) :
    EachTuple rel e (Omega.numeral h n) V W := by
  intro s g
  obtain ⟨t,f,p⟩ := transportTuple eg ev ew g
  refine ⟨t,f,p,fun a b ok => ?_⟩
  obtain ⟨x,u,hx,hu,k⟩ := p a ok.1
  obtain ⟨y,v,hy,hv,l⟩ := p b ok.2
  have q := pairTransfer eg k l
  exact ⟨(valuesAt Eq (single g.1) hx hy).trans
      (q.1.trans (valuesAt Eq (single f.1) hu hv).symm),
    (valuesAt rel (single g.1) hx hy).trans
      (q.2.trans (valuesAt rel (single f.1) hu hv).symm)⟩

def assignments : Form 14 := L1.Top.part a 6 (atAllWidths 5 3 4)

theorem assignmentPA {Γ : Context 14} (s : Proof Γ Shift.tuple) :
    Proof Γ assignments := by
  apply I.consequence
  intro N _ _ σ c
  have d := (Batch.seedAt σ).mp (soundCtx s.fst σ c)
  have eg : σ 0 = Names.graph (S (σ 6)) := soundCtx s.snd σ c
  let θ := Batch.assignment d
  apply (Semantics.part stage (atAllWidths 5 3 4 (m := 6)) σ θ rfl (fun _ => rfl)).mpr
  rw [holds_widths]
  intro n hn
  obtain ⟨k,hk⟩ := (Omega.inOmega n).mp hn
  have hn' : n = Omega.numeral _ k := Subtype.ext hk
  rw [hn']
  exact allTuples (j := S (σ 6)) eg d.src
    (d.tgt.trans (congrArg Names.boundary (Batch.norm σ))) k

#print axioms allTuples
#print axioms assignmentPA
end LTF.H6.Atomic
