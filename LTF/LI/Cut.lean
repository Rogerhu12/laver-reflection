import LTF.LI.Shape
import LTF.LI.Visit

/-! Old labels are closed under intersections with arbitrary rows.
For two distinct thresholds, the smaller one can be represented below
the old marker by keeping the productive test and replacing the cell. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a source)
open LTF.G.UnitPA.Coded (number_below positive_below)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096
variable {M : Type} [Ops M] [IsPA M]

private theorem sharedHead (ρ : Fin 8 → M) (C b : M)
    (h : sat (ext (pair C b) ρ) q.record) : Gets (ρ 3) (num 0) C := by
  change sat _ E.Coded.record at h
  rw [E.Coded.record,sat_sub,sat_sub,sat_sub,E.Coded.onTriple,sat_sub,sat_sub,sat_sub] at h
  simp only [E.Coded.rawRecord,hide,sat_ex,E.Coded.Data.equations,sat_and] at h
  obtain ⟨s,H,n,d,p,x,l,v,u,w⟩ := h
  let t : Fin 8 → M := ext s (ext H (ext n (ext d (ext p (ext x (ext l (ext v Fin.elim0)))))))
  let f : Fin 11 → M := ext s (ext H (ext n (ext d (ext x (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))))
  have trial : ρ 3 = A.Model.pack t := u
  have code : pair C b = pair s (A.Model.pack (fun i : Fin 10 => f i.succ)) := w
  rw [trial,(pair_inj code).1]
  exact gets_pack t 0

private def cell (d c j : M) : Fin 7 → M :=
  ext d (ext c (ext j (fun _ : Fin 4 => num 0)))

private theorem fresh (ρ : Fin 8 → M) (d c b : M) :
    ∃ j, ¬ sat (ext (pair (A.Model.pack (cell d c j)) b) ρ) q.record := by
  by_cases h : sat (ext (pair (A.Model.pack (cell d c (num 0))) b) ρ) q.record
  · refine ⟨S (num 0),?_⟩
    intro h'
    have eq := gets_unique (sharedHead ρ _ b h') (sharedHead ρ _ b h)
    have g := gets_pack (cell d c (S (num 0))) 2
    rw [eq] at g
    exact succ_ne_zero (num 0) (gets_unique g (gets_pack (cell d c (num 0)) 2))
  · exact ⟨num 0,h⟩

theorem codeBelow (ρ : Fin 8 → M) (xs : Fin 7 → M) (b p : M) :
    B ρ (pair (A.Model.pack xs) b) p ↔ lt (xs 6) p :=
  positive_below (ext (pair (A.Model.pack xs) b) (ext p ρ)) (.var 0) (.var 1) xs b rfl

theorem recode (ρ : Fin 8 → M) (live : Live ρ) (d : M) :
    ∃ z, (∀ p, lt (num 0) p → B ρ z p) ∧ (∀ x, E ρ x z ↔ B ρ x d) := by
  obtain ⟨y,no,run⟩ := live
  obtain ⟨c,b,replace⟩ := replaceCell ρ y no run
  obtain ⟨j,hj⟩ := fresh ρ d c b
  let xs := cell d c j
  let z := pair (A.Model.pack xs) b
  have pos : sat (ext d (ext z ρ)) G.UnitPA.positive :=
    (G.UnitPA.positive_spec ρ d z).mpr
      ⟨A.Model.pack (fun i : Fin 6 => xs i.succ),b,rfl⟩
  have ok : activeAt ρ z := replace _ (gets_pack xs 1) hj
  exact ⟨z,fun p h => (codeBelow ρ xs b p).mpr h,positiveRow ρ z d hj pos ok⟩

def Slice (ρ : Fin 8 → M) (t s : M) :=
  ∃ b, O ρ b ∧ ∀ x, E ρ x b ↔ E ρ x t ∧ E ρ x s

omit [IsPA M] in
private theorem leftSlice {ρ : Fin 8 → M} {t s : M} (o : O ρ t)
    (sub : ∀ x, E ρ x t → E ρ x s) : Slice ρ t s :=
  ⟨t,o,fun x => ⟨fun h => ⟨h,sub x h⟩,And.left⟩⟩

omit [IsPA M] in
private theorem rightSlice {ρ : Fin 8 → M} {t s : M} (o : O ρ s)
    (sub : ∀ x, E ρ x s → E ρ x t) : Slice ρ t s :=
  ⟨s,o,fun x => ⟨fun h => ⟨sub x h,h⟩,And.right⟩⟩

private theorem inside (ρ : Fin 8 → M) (x n d : M) (h : N x n) : B ρ x d := by
  obtain ⟨i,e,_⟩ := h
  exact number_below (ext x (ext d ρ)) (.var 0) (.var 1) i e

private theorem oldNum {ρ : Fin 8 → M} {t s : M} (o : O ρ t)
    {n : M} (eq : s = pair (num 0) n) : O ρ s :=
  eq.symm ▸ numeralOld ρ o n

theorem sliceAt (ρ : Fin 8 → M) (t : M) (o : O ρ t) (s : M) : Slice ρ t s := by
  obtain ⟨p,hp,_⟩ := (source.old_spec ρ t).mp o
  rcases shape ρ p hp s with empty | ⟨n,eq,ns⟩ | ⟨c,sc,hc⟩
  · refine ⟨LT3.bottom,numeralOld ρ o (num 0),fun x => ?_⟩
    exact ⟨fun e => (LT3.empty ρ x e).elim,fun h => (empty x h.2).elim⟩
  · rcases shape ρ p hp t with none | ⟨m,_,mt⟩ | ⟨d,td,_⟩
    · exact leftSlice o fun x h => (none x h).elim
    · by_cases lt : A.Model.lt n m
      · apply rightSlice (oldNum o eq)
        intro x h
        obtain ⟨i,e,u⟩ := (ns x).mp h
        exact (mt x).mpr ⟨i,e,lt_trans u lt⟩
      · apply leftSlice o
        intro x h
        obtain ⟨i,e,u⟩ := (mt x).mp h
        exact (ns x).mpr ⟨i,e,lt_of_lt_of_le u (le_of_not_lt lt)⟩
    · exact rightSlice (oldNum o eq) fun x h => (td x).mpr (inside ρ x n d ((ns x).mp h))
  · rcases shape ρ p hp t with none | ⟨m,_,mt⟩ | ⟨d,td,hd⟩
    · exact leftSlice o fun x h => (none x h).elim
    · exact leftSlice o fun x h => (sc x).mpr (inside ρ x m c ((mt x).mp h))
    · by_cases sm : lt c d
      · have pos : lt (num 0) p ∧ Live ρ := by
          rcases hd with ⟨e,_⟩|⟨live,pos⟩
          · subst d
            refine ⟨lt_of_le_of_lt (zero_le c) sm,?_⟩
            rcases hc with ⟨e,_⟩|⟨live,_⟩
            · subst c
              exact (lt_irrefl p sm).elim
            · exact live
          · exact ⟨pos o,live⟩
        obtain ⟨b,hb,bc⟩ := recode ρ pos.2 c
        refine ⟨b,(oldMarker ρ p hp b).mpr (hb p pos.1),fun x => ?_⟩
        rw [bc x,td x,sc x]
        exact ⟨fun h => ⟨mono ρ x c d (le_of_not_lt (lt_asymm sm)) h,h⟩,And.right⟩
      · exact leftSlice o fun x h => (sc x).mpr
          (mono ρ x d c (le_of_not_lt sm) ((td x).mp h))

theorem cutAny (Γ : Context 8) : Proof Γ (Rows.cut a) := by
  apply I.consequence
  intro K _ _ ρ _
  simp only [Rows.cut,sat,sat_ex,sat_and,sat_iff,atUn 1,atUn 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3,oldAt]
  exact sliceAt ρ

theorem cut : Proof (r.qualified q) (Rows.cut a) := cutAny _

#print axioms recode
#print axioms cut
end LTF.LI
