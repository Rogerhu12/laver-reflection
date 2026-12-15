import LTF.HUGE.Rows
import LTF.Transfer.Compose
import LTF.A.HoldsCollection

/-! Read and write tapes at the depth of the shared arithmetic graph.
The dummy slot for the source sentence is retained throughout. -/
namespace LTF.HUGE.Rows
open LaverReflection (T slot tag tape someF)
open LTF.Transfer
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (Prov Seen Read Good E V Stable stable_tag stable_slot
  st_nil st_more stack prior e_tape v_tag)

variable {M : Type} [Ops M] {I J : SchemeData M} {R : LaverReflection.Rule}

def Decodes (R : LaverReflection.Rule) (I : SchemeData M) :=
  ∀ e : Fin 8 → M,
    E e (R (prior (slot 3) (slot 5) (slot 6)) (slot 7)) ↔
      row I (Seen (e 4) (e 2) (e 1)) (e 0)

theorem conclusion (dc : Decodes R I) (e : Fin 2 → M) (t : T) (ht : Stable 2 t) :
    E e (someF fun d => tape R d t) ↔ Prov (row I) (V e t) := by
  rw [e_tape e ht]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    refine ⟨b,l,c,⟨hb,hc,?_⟩,last⟩
    intro i hi
    obtain ⟨r,read,step⟩ := rows i hi
    exact ⟨r,read,(dc (stack (ext d e) b l c i r)).mp step⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    let d := pair b (pair l c)
    refine ⟨d,b,l,c,rfl,hb,hc,last,?_⟩
    intro i hi
    obtain ⟨r,read,step⟩ := rows i hi
    exact ⟨r,read,(dc (stack (ext d e) b l c i r)).mpr step⟩

theorem codeAt (dc : Decodes R I) (s q : M) :
    Proves (fun d t => tape R d (tag 5 [t])) s q ↔ Prov (row I) (H.pack 5 [q]) := by
  let e := ext q (ext s Fin.elim0)
  have h := conclusion dc e (tag 5 [slot 1])
    (stable_tag _ (st_more (stable_slot (by decide : 1 < 2)) st_nil))
  rw [v_tag, List.map_cons, List.map_nil] at h
  exact (sat_ex e (tape R (slot 2) (tag 5 [slot 1]) 3)).symm.trans h

theorem definableProv (dc : Decodes R I) : Definable (Prov (row I)) := by
  let f := (someF fun d => tape R d (slot 1)) 2
  have eq : Prov (row I) = (fun r : M => sat (ext r (ext (num 0) Fin.elim0)) f) := by
    funext r
    exact propext (conclusion dc (ext r (ext (num 0) Fin.elim0))
      (slot 1) (stable_slot (by decide : 1 < 2))).symm
  rw [eq]
  apply Cutoff.dp_sat f (fun e : Fin 1 → M => ext (e 0) (ext (num 0) Fin.elim0))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  · refine Fin.cases ?_ (fun v => Fin.elim0 v) j
    exact dt_const (num 0)

theorem sameSentence [IsPA M] {U : LaverReflection.Rule}
    (fromR : Decodes R I) (toU : Decodes U J) (changeScheme : Replaces I J) (s q : M) :
    Proves (fun d t => tape R d (tag 5 [t])) s q →
      Proves (fun d t => tape U d (tag 5 [t])) s q :=
  fun p => (codeAt toU s q).mpr
    (convert (definableProv toU) changeScheme ((codeAt fromR s q).mp p))

#print axioms sameSentence
end LTF.HUGE.Rows
