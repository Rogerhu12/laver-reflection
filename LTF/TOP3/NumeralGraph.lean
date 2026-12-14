import LTF.TOP3.NumeralOrder
import LTF.TOP2.Update

/-!
# Internal graphs on arithmetic initial segments

Construct the graph of a term on all PA positions below a bound.
Induction takes place on the PA bound, using only definable tests
on representatives. The graph itself belongs to the set structure.
-/
namespace LTF.TOP3.Reading.Numbers
open LTF.A.Model
open LTF.L1
open LTF.B.ArithGraph
variable {M α : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {r : α → α → Prop} {R : Reading a ρ r} (N : R.Numbers) {g : M → M}

def TermMap (g : M → M) :=
  ∀ {n : Nat} {v : (Fin n → M) → M}, DT v → DT (fun e => g (v e))

private theorem detect (dg : TermMap g) (p : Scoped 3)
    {F : α → α → α → Prop}
    (read : ∀ x y z, B.Fm.Holds r (triple x y z) p.body ↔ F x y z) :
    ∃ t : M → M → Prop, Definable₂ t ∧
      ∀ i {d x}, R.link d x → (t i d ↔ F x (N.obj i) (N.obj (g i))) := by
  obtain ⟨q,dq,spec⟩ := N.linkDef
  let test := fun i d => ∃ u v, q i u ∧ q (g i) v ∧
    sat (ext v (ext u (ext d ρ))) (Top.part a 3 p)
  have dt : Definable₂ test := by
    unfold Definable₂ test
    apply dp_ex
    apply dp_ex
    apply dp_and (app₂ dq (dt_var 2) (dt_var 1))
    apply dp_and (app₂ dq (dg (dt_var 2)) (dt_var 0))
    apply Cutoff.dp_sat
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact dt_var 0
    refine Fin.cases ?_ (fun k => ?_) j
    · exact dt_var 1
    refine Fin.cases ?_ (fun j => ?_) k
    · exact dt_var 3
    · exact dt_const (ρ j)
  refine ⟨test,dt,?_⟩
  intro i d x hd
  have atNames {u v} (hu : R.link u (N.obj i)) (hv : R.link v (N.obj (g i))) :
      sat (ext v (ext u (ext d ρ))) (Top.part a 3 p) ↔ F x (N.obj i) (N.obj (g i)) := by
    refine (R.part p (ext v (ext u (ext d ρ))) (triple x (N.obj i) (N.obj (g i))) rfl ?_).trans (read ..)
    intro k
    match k with
    | 0 => exact hd
    | 1 => exact hu
    | k+2 =>
      have eq : index 3 (k+2) = 0 := by apply Fin.ext; change 3-1-(k+2) = 0; omega
      rw [eq]
      exact hv
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    exact (atNames ((spec i u).mp hu) ((spec (g i) v).mp hv)).mp h
  · intro h
    obtain ⟨u,hu⟩ := R.onto (N.obj i)
    obtain ⟨v,hv⟩ := R.onto (N.obj (g i))
    exact ⟨u,v,(spec i u).mpr hu,(spec (g i) v).mpr hv,(atNames hu hv).mpr h⟩

theorem entryDef (dg : TermMap g) (f : α) :
    Definable (fun i => Entry r f (N.obj i) (N.obj (g i))) := by
  obtain ⟨p,dp,h⟩ := N.detect dg (entry 0 1 2) (F := Entry r)
    (fun x y z => holds_entry (s := triple x y z) (m := 3) 0 1 2)
  obtain ⟨b,hb⟩ := R.onto f
  have eq : (fun i => Entry r f (N.obj i) (N.obj (g i))) = (fun i => p i b) := by
    funext i
    exact propext (h i hb).symm
  rw [eq]
  exact app₂ dp (dt_var 0) (dt_const b)

def Graph (g : M → M) (n : M) (f : α) :=
  ∀ w, r w f ↔ ∃ i, lt i n ∧ Pair r w (N.obj i) (N.obj (g i))

theorem graphDef (dg : TermMap g) :
    Definable (fun n => ∃ f, N.Graph g n f) := by
  obtain ⟨p,dp,read⟩ := N.detect dg (orderedPair 0 1 2) (F := Pair r)
    (fun x y z => holds_pair (s := triple x y z) (m := 3) 0 1 2)
  obtain ⟨e,de,edge⟩ := detectOfShown (R := R) (P := r)
    (Shown.member (Name.slot R 0) (Name.slot R 1))
  let dom := fun d => sat (ext d ρ) a.upper
  have du : Definable dom := upperDef
  let search := fun n => ∃ b, dom b ∧
    ∀ d, dom d → (e d b ↔ ∃ i, lt i n ∧ p i d)
  have ds : Definable search := by
    unfold search
    definable
  have eq : (fun n => ∃ f, N.Graph g n f) = search := by
    funext n
    apply propext
    constructor
    · rintro ⟨f,graph⟩
      obtain ⟨b,hb⟩ := R.onto f
      refine ⟨b,(R.typed _).mpr ⟨f,hb⟩,?_⟩
      intro d hd
      obtain ⟨w,hw⟩ := (R.typed _).mp hd
      exact (edge hw hb).trans ((graph w).trans (exists_congr fun i =>
        and_congr Iff.rfl (read i hw).symm))
    · rintro ⟨b,hb,graph⟩
      obtain ⟨f,hf⟩ := (R.typed _).mp hb
      refine ⟨f,?_⟩
      intro w
      obtain ⟨d,hd⟩ := R.onto w
      exact (edge hd hf).symm.trans ((graph d ((R.typed _).mpr ⟨w,hd⟩)).trans
        (exists_congr fun i => and_congr Iff.rfl (read i hd)))
  rw [eq]
  exact ds

include N in
theorem makePair (x y : α) : ∃ p, Pair r p x y := by
  have two (u v : α) : ∃ c, Doubleton r c u v := by
    obtain ⟨t,ht⟩ := N.put (N.obj (num 0)) u
    obtain ⟨c,hc⟩ := N.put t v
    refine ⟨c,fun w => ?_⟩
    rw [hc,ht]
    exact or_congr ⟨fun h => h.resolve_left (N.zero w),Or.inr⟩ Iff.rfl
  obtain ⟨u,hu⟩ := two x x
  obtain ⟨v,hv⟩ := two x y
  obtain ⟨p,hp⟩ := two u v
  exact ⟨p,u,v,hu,hv,hp⟩

theorem graph (dg : TermMap g) (n : M) : ∃ f, N.Graph g n f := by
  refine induction_on n (N.graphDef dg) ?_ ?_
  · exact ⟨N.obj (num 0),fun w => ⟨fun h => (N.zero w h).elim,
      fun ⟨i,h,_⟩ => (not_lt_zero i h).elim⟩⟩
  rintro m ⟨f,hf⟩
  obtain ⟨p,hp⟩ := N.makePair (N.obj m) (N.obj (g m))
  obtain ⟨t,ht⟩ := N.put f p
  refine ⟨t,fun w => (ht w).trans ?_⟩
  constructor
  · rintro (h|eq)
    · obtain ⟨i,l,pair⟩ := (hf w).mp h
      exact ⟨i,lt_trans l (lt_succ_self _),pair⟩
    · subst w
      exact ⟨m,lt_succ_self _,hp⟩
  · rintro ⟨i,l,pair⟩
    rcases lt_succ.mp l with low|rfl
    · exact .inl ((hf w).mpr ⟨i,low,pair⟩)
    · exact .inr (TOP2.Update.pair_unique N.extn pair hp)

#print axioms entryDef
#print axioms graphDef
#print axioms graph
end LTF.TOP3.Reading.Numbers
