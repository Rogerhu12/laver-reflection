import LTF.TOP3.OrbitTable

/-! Uniform bounds for copying an entire previous table. Every read
of a child row takes place on a genuine address. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l B r z y u v c d : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def radius (l s B : M) := pair (S l) (pair (pow (num 2) s) B)

theorem Admits.low (a : Admits L P r z) (p : Env.Finite P B) : lt z (radius l s B) := by
  obtain ⟨i,j,x,rfl,f⟩ := a
  exact pair_lt_pair (lt_succ.mpr f.1) (pair_lt_pair f.2.1.small (p.small f.2.2.2))

theorem Reach.ends (a : Reach L P r z y) : Admits L P r z ∧ Admits L P r y := by
  obtain ⟨i,j,x,k,q,w,rfl,rfl,f,g,_⟩ := a
  exact ⟨⟨_,_,_,rfl,f⟩,_,_,_,rfl,g⟩

theorem Switch.ends {x : M} (a : Switch L e r x z y) : Admits L P r y := by
  obtain ⟨i,j,v,w,rfl,rfl,f,_⟩ := a
  exact ⟨_,_,_,rfl,f⟩

def Sync (B u v d : M) := ∀ c, lt c d → ∀ z, lt z B →
  (Pos u c z ↔ Pos v c z) ∧ (Neg u c z ↔ Neg v c z)

theorem Denied.sync {U V : M → Prop} (g : ∀ w, Admits L P r w → (U w ↔ V w)) :
    Denied L P r U z ↔ Denied L P r V z :=
  ⟨fun h w e p => h w e ((g w e.ends.2).mpr p),
    fun h w e p => h w e ((g w e.ends.2).mp p)⟩

theorem Projected.sync {x : M} {U V : M → Prop} (g : ∀ w, Admits L P r w → (U w ↔ V w)) :
    Projected L e r x U z ↔ Projected L e r x V z :=
  ⟨fun ⟨w,a,p⟩ => ⟨w,a,(g w a.ends).mp p⟩,fun ⟨w,a,p⟩ => ⟨w,a,(g w a.ends).mpr p⟩⟩

theorem Closed.sync {U V : M → Prop} (g : ∀ w, Admits L P r w → (U w ↔ V w)) :
    Closed L P r U → Closed L P r V :=
  fun h a b f p => (g b f.ends.2).mp (h a b f ((g a f.ends.1).mpr p))

theorem Sync.read (p : Env.Finite P B) (k : Sync (radius l s B) u v d)
    (lo : le c d) (az : Admits L P r z) :
    ReadPos L e atom u c r z ↔ ReadPos L e atom v c r z := by
  by_cases n : Height.Nonleaf c
  · rcases n with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨x,a,rfl⟩
    · rw [oppRead,oppRead]
      exact (k a (lt_of_lt_of_le (Height.negSmall a) lo) z (az.low p)).2
    · rw [arrowRead,arrowRead]
      apply Denied.sync
      intro w aw
      exact and_congr (k a (lt_of_lt_of_le (Height.left ..) lo) w (aw.low p)).1
        (k b (lt_of_lt_of_le (Height.right ..) lo) w (aw.low p)).2
    · rcases zero_or_succ r with rfl|⟨m,rfl⟩
      · have impossible (w : M) (g : ReadPos L e atom w (quant x a) (num 0) z) : False := by
          rcases g with ⟨_,f,_⟩|⟨_,_,f,_⟩|⟨_,_,_,_,bad,_⟩|⟨no,_⟩
          · exact (show (4 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj f).1)
          · exact (show (4 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj f).1)
          · exact succ_ne_zero _ bad
          exact no (.inr (.inr ⟨_,_,rfl⟩))
        exact iff_of_false (impossible _) (impossible _)
      rw [quantRead,quantRead]
      apply Denied.sync
      intro _ _
      apply Projected.sync
      exact fun w aw => (k a (lt_of_lt_of_le (Height.sub ..) lo) w (aw.low p)).2
  rw [leafRead _ _ _ _ _ _ n,leafRead _ _ _ _ _ _ n]

theorem Written.copy (g : Written L e atom v c r) (p : Env.Finite P B)
    (k : Sync (radius l s B) u v d) (hc : lt c d) : Written L e atom u c r := by
  refine ⟨Closed.sync (U := Pos v c) (fun w a => (k _ hc w (a.low p)).1.symm) g.1,?_,?_⟩
  · intro z a
    exact (k _ hc z (a.low p)).1.trans ((g.2.1 z a).trans (k.read p (le_of_lt hc) a).symm)
  · intro z a
    refine (k _ hc z (a.low p)).2.trans ((g.2.2 z a).trans ?_)
    exact Denied.sync fun w f => (k _ hc w (f.low p)).1.symm

#print axioms Written.copy
end LTF.TOP3.Command
