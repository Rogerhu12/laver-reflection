import LTF.TOP2.TagFounded
import LTF.TOP2.InterfaceTag

/-!
# Bisimulation from the extension test on the guarded levels

The extension test gives the converse to the matching law. Symmetry
and transitivity then follow by taking a minimal first component of
a failing pair or triple. The failure predicates use the arithmetic
similarity formula on the padded copy of these same levels.

This supplies two of the four raw cuts. The diagonal and extension
tests, as well as the six translated table matrices, remain explicit.
-/
namespace LTF.TOP2.TagBisim
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial5)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path data)
open LTF.TOP2.TagLevel (Point reader relation definableMinimum)
open LTF.TOP2.Intersections (combine)
open LTF.TOP2.Quotient
open LTF.B.Fm (setAt)

variable {α : Type} {r : α → α → Prop}

def ExtensionCut (r : α → α → Prop) :=
  ∀ t a b, G.Slice r (G.Scan r (G.Trim r t (G.Extra r a b)))

def Complete (r : α → α → Prop) :=
  ∀ x y, G.MatchRow r (G.Sim r) x y → G.Sim r x y

theorem complete (rows : G.Rows r) (more : ExtensionCut r) : Complete r := by
  intro x y h
  refine G.bis_local (R := G.Extra r x y) rows (fun t => more t x y) ?_ (.inr ⟨rfl,rfl⟩)
  intro a b e
  have m : G.MatchRow r (G.Sim r) a b := by
    rcases e with s | ⟨rfl,rfl⟩
    · exact s.matching
    · exact h
  exact m.mono (fun _ _ s => .inl s)

variable {M : Type} [Ops M]

/-- The variables x and y precede exactly the eight trial slots.
Neither formula calls the new cuts or a quotient. -/
theorem represented (f P : Form 10) (ρ : Fin 8 → M) :
    ∃ S : M → M → Prop, Definable₂ S ∧ ∀ x y : Point f ρ,
      S x.val y.val ↔ G.Sim (relation f P ρ) x y := by
  let o := combine f reader (Probes.test f reader P)
  let U := (data f reader).old
  let E := (Guard.guarded f o).edge
  let B := Interface.Tag.padded U E
  let a := TagTest.levels U B
  have fits : TagTest.Fits U E ρ (TagCut.prior f reader ρ) (GuardCut.edge f o ρ) :=
    ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have C := Interface.Tag.component (a := a) (U := U) (E := E) rfl fits
  refine ⟨fun x y => sat (ext x (ext y ρ)) (Endpoint.Raw.sim B),
    LabelProfiles.binary (Endpoint.Raw.sim B) ρ,fun x y => ?_⟩
  exact (LV.simAt B ρ x.val y.val).trans (C.similar x y)

variable [IsPA M]
variable {f P : Form 10} {ρ : Fin 8 → M}
  (tr : sat ρ trial5.lift.lift.lift) (p : M) (hp : sat (ext p ρ) (first path))
  (back : Complete (relation f P ρ))

include tr hp back in
theorem reflexive (x : Point f ρ) : G.Sim (relation f P ρ) x x := by
  obtain ⟨S,dS,sim⟩ := represented f P ρ
  apply Classical.byContradiction
  intro bad
  let D := fun a => ¬ S a a
  have dD : Definable D := dp_not (app₂ dS (dt_var 0) (dt_var 0))
  obtain ⟨y,err,minimal⟩ := definableMinimum f P ρ tr p hp dD x
    (fun h => bad ((sim x x).mp h))
  have below (u : Point f ρ) (e : relation f P ρ u y) : G.Sim (relation f P ρ) u u :=
    (sim u u).mp (Classical.byContradiction (minimal u e))
  exact err ((sim y y).mpr (back y y
    ⟨fun u e => ⟨u,e,below u e⟩,fun u e => ⟨u,e,below u e⟩⟩))

include tr hp back in
theorem symmetric {x y : Point f ρ} (xy : G.Sim (relation f P ρ) x y) :
    G.Sim (relation f P ρ) y x := by
  obtain ⟨S,dS,sim⟩ := represented f P ρ
  apply Classical.byContradiction
  intro bad
  let A := TagCut.prior f reader ρ
  have dA : Definable A := I.Translate.PAInd.definableAt ρ (data f reader).old
  let D := fun a => ∃ b, A b ∧ S a b ∧ ¬ S b a
  have dD : Definable D :=
    dp_ex (R := fun e : Fin 1 → M => fun b => A b ∧ S (e 0) b ∧ ¬ S b (e 0))
      (dp_and (app₁ dA (dt_var 0))
        (dp_and (app₂ dS (dt_var 1) (dt_var 0))
          (dp_not (app₂ dS (dt_var 0) (dt_var 1)))))
  have failedAt : D x.val := ⟨y.val,y.property,(sim x y).mpr xy,fun e => bad ((sim y x).mp e)⟩
  obtain ⟨a,⟨z,hz,az,no⟩,minimal⟩ := definableMinimum f P ρ tr p hp dD x failedAt
  let b : Point f ρ := ⟨z,hz⟩
  have ab := (sim a b).mp az
  have below (u v : Point f ρ) (ua : relation f P ρ u a)
      (uv : G.Sim (relation f P ρ) u v) : G.Sim (relation f P ρ) v u := by
    apply (sim v u).mp
    apply Classical.byContradiction
    exact fun miss => minimal u ua ⟨v.val,v.property,(sim u v).mpr uv,miss⟩
  apply no
  apply (sim b a).mpr
  apply back b a
  constructor
  · intro v vb
    obtain ⟨u,ua,uv⟩ := ab.matching.2 v vb
    exact ⟨u,ua,below u v ua uv⟩
  · intro u ua
    obtain ⟨v,vb,uv⟩ := ab.matching.1 u ua
    exact ⟨v,vb,below u v ua uv⟩

include tr hp back in
theorem transitive {x y z : Point f ρ}
    (xy : G.Sim (relation f P ρ) x y) (yz : G.Sim (relation f P ρ) y z) :
    G.Sim (relation f P ρ) x z := by
  obtain ⟨S,dS,sim⟩ := represented f P ρ
  apply Classical.byContradiction
  intro bad
  let A := TagCut.prior f reader ρ
  have dA : Definable A := I.Translate.PAInd.definableAt ρ (data f reader).old
  let D := fun a => ∃ b c, A b ∧ A c ∧ S a b ∧ S b c ∧ ¬ S a c
  have dD : Definable D :=
    dp_ex (R := fun e : Fin 1 → M => fun b =>
      ∃ c, A b ∧ A c ∧ S (e 0) b ∧ S b c ∧ ¬ S (e 0) c)
      (dp_ex (R := fun e : Fin 2 → M => fun c =>
        A (e 0) ∧ A c ∧ S (e 1) (e 0) ∧ S (e 0) c ∧ ¬ S (e 1) c)
        (dp_and (app₁ dA (dt_var 1))
          (dp_and (app₁ dA (dt_var 0))
            (dp_and (app₂ dS (dt_var 2) (dt_var 1))
              (dp_and (app₂ dS (dt_var 1) (dt_var 0))
                (dp_not (app₂ dS (dt_var 2) (dt_var 0))))))))
  have failedAt : D x.val := ⟨y.val,z.val,y.property,z.property,
    (sim x y).mpr xy,(sim y z).mpr yz,fun e => bad ((sim x z).mp e)⟩
  obtain ⟨a,⟨i,j,hi,hj,ai,ij,no⟩,minimal⟩ := definableMinimum f P ρ tr p hp dD x failedAt
  let b : Point f ρ := ⟨i,hi⟩
  let c : Point f ρ := ⟨j,hj⟩
  have ab := (sim a b).mp ai
  have bc := (sim b c).mp ij
  have below (u v w : Point f ρ) (ua : relation f P ρ u a)
      (uv : G.Sim (relation f P ρ) u v) (vw : G.Sim (relation f P ρ) v w) :
      G.Sim (relation f P ρ) u w := by
    apply (sim u w).mp
    apply Classical.byContradiction
    exact fun miss => minimal u ua ⟨v.val,w.val,v.property,w.property,
      (sim u v).mpr uv,(sim v w).mpr vw,miss⟩
  apply no
  apply (sim a c).mpr
  apply back a c
  constructor
  · intro u ua
    obtain ⟨v,vb,uv⟩ := ab.matching.1 u ua
    obtain ⟨w,wc,vw⟩ := bc.matching.1 v vb
    exact ⟨w,wc,below u v w ua uv vw⟩
  · intro w wc
    obtain ⟨v,vb,vw⟩ := bc.matching.2 w wc
    obtain ⟨u,ua,uv⟩ := ab.matching.2 v vb
    exact ⟨u,ua,below u v w ua uv vw⟩

private theorem sameSlice (more : ExtensionCut r) (t : α) (refl : G.Sim r t t)
    (R : α → α → Prop) (h : ∀ a b, R a b ↔ G.Sim r a b) :
    G.Slice r (G.Scan r (G.Trim r t R)) := by
  have eq : R = G.Extra r t t := by
    funext a b
    apply propext
    refine (h a b).trans ⟨Or.inl,?_⟩
    rintro (s | ⟨rfl,rfl⟩)
    · exact s
    · exact refl
  rw [eq]
  exact more t t t

include tr hp in
/-- The extension instances needed here range over all raw names,
including distinct labels with identical rows. -/
theorem level
    (diag : ∀ t, G.Slice (relation f P ρ) (G.Scan (relation f P ρ)
      (G.Trim (relation f P ρ) t Eq)))
    (more : ExtensionCut (relation f P ρ)) : G.Level (relation f P ρ) := by
  have pos := TagRecord.pathPositive ρ tr p ((G.UnitPA.first_spec path ρ p).mp hp).1
  have rows := TagLevel.rows f P ρ tr p hp pos
  have fixed := complete rows more
  have self := reflexive tr p hp fixed
  refine ⟨rows,⟨diag,?_,?_,more⟩⟩
  · intro t
    apply sameSlice more t (self t) (fun x y => G.Sim (relation f P ρ) y x)
    exact fun _ _ => ⟨symmetric tr p hp fixed,symmetric tr p hp fixed⟩
  · intro t
    apply sameSlice more t (self t) (G.Chain (relation f P ρ))
    intro a b
    constructor
    · rintro ⟨c,ac,cb⟩
      exact transitive tr p hp fixed ac cb
    · exact fun ab => ⟨a,self a,ab⟩

/-- These are the first and fourth raw tests followed by the
unchanged translations of the six table matrices. -/
def rawEightMatrices : List B.Fm :=
  RawCut.diagonal.body :: RawCut.extended.body ::
    sixMatrices.map (fun q => (Quotient.matrix q).body)

theorem rawEightMatrices_length : rawEightMatrices.length = 8 := by
  rw [rawEightMatrices,List.length_cons,List.length_cons,List.length_map] <;> rfl

def Eight (r : α → α → Prop) :=
  ∀ q ∈ rawEightMatrices, B.Valid r (B.ZAx.sep q).form

private theorem diagonalOf (tests : Eight r) :
    ∀ t, G.Slice r (G.Scan r (G.Trim r t Eq)) := by
  intro t b
  let σ := fun _ : Nat => t
  obtain ⟨d,row⟩ := separate (p := RawCut.diagonal.body)
    (tests RawCut.diagonal.body (.head _)) σ b
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl
    (RawCut.holds_diagonal (r := r) (θ := setAt σ 0 x)))⟩

theorem extensionOf (tests : Eight r) : ExtensionCut r := by
  intro t a b u
  let σ := fun i : Nat => if i = 1 then t else if i = 2 then a else b
  obtain ⟨d,row⟩ := separate (p := RawCut.extended.body)
    (tests RawCut.extended.body (.tail _ (.head _))) σ u
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl
    (RawCut.holds_extended (r := r) (θ := setAt σ 0 x)))⟩

private theorem flippedOf (L : G.Level r) :
    B.Valid r (B.ZAx.sep RawCut.flipped.body).form := by
  apply Quotient.rawValidOfSlices RawCut.flipped.body
  intro θ b
  obtain ⟨d,row⟩ := L.flip (θ 1) b
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl
    (RawCut.holds_flipped (r := r) (θ := setAt θ 0 x)).symm)⟩

private theorem compositeOf (L : G.Level r) :
    B.Valid r (B.ZAx.sep RawCut.composite.body).form := by
  apply Quotient.rawValidOfSlices RawCut.composite.body
  intro θ b
  obtain ⟨d,row⟩ := L.comp (θ 1) b
  exact ⟨d,fun x => (row x).trans (and_congr Iff.rfl
    (RawCut.holds_composite (r := r) (θ := setAt θ 0 x)).symm)⟩

private theorem putBack {d e g h : B.Fm} {tail : List B.Fm} {A : B.Fm → Prop}
    (base : ∀ q ∈ d :: e :: tail, A q) (ag : A g) (ah : A h) :
    ∀ q ∈ d :: g :: h :: e :: tail, A q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hs
  · exact base _ (.head _)
  rcases List.mem_cons.mp hs with rfl|hs
  · exact ag
  rcases List.mem_cons.mp hs with rfl|hs
  · exact ah
  exact base _ (.tail _ hs)

include tr hp in
theorem ten (tests : Eight (relation f P ρ)) :
    Interface.RawTenSeparation (relation f P ρ) := by
  have L := level tr p hp (diagonalOf tests) (extensionOf tests)
  exact putBack (d := RawCut.diagonal.body) (e := RawCut.extended.body)
    (g := RawCut.flipped.body) (h := RawCut.composite.body)
    (tail := sixMatrices.map (fun q => (Quotient.matrix q).body))
    (A := fun q => B.Valid (relation f P ρ) (B.ZAx.sep q).form)
    tests (flippedOf L) (compositeOf L)

#print axioms complete
#print axioms represented
#print axioms reflexive
#print axioms symmetric
#print axioms transitive
#print axioms level
#print axioms rawEightMatrices_length
#print axioms extensionOf
#print axioms ten
end LTF.TOP2.TagBisim
