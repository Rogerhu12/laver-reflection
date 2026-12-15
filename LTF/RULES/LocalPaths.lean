import LTF.RULES.Paths

/-! Read a path inside a single certificate. No persistence argument
or bound on the selector is needed to extract an actual finite chain. -/
namespace LTF.RULES.LocalPaths
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (Choices negCode)
open Tower (names)
open Chains (NonOrd Route)
variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choices M} {b p s c e a d i j x y : M}

theorem negTrue (m : Free.Mask D W b p s)
    (h : Free.Forces p s (negCode c) e True) : Free.Forces p s c e False := by
  intro u ok
  obtain ⟨v,hv,keep⟩ := Free.extend m ok (S (negCode c))
  exact iff_of_false (fun z =>
    (hv.neg (lt_succ_self _)).mp ((h v hv).mpr trivial)
      ((keep c (lt_succ_self _)).mp z)) id

theorem negFalse (m : Free.Mask D W b p s)
    (h : Free.Forces p s (negCode c) e False) : Free.Forces p s c e True := by
  intro u ok
  obtain ⟨v,hv,keep⟩ := Free.extend m ok (S (negCode c))
  apply iff_true_intro
  apply (keep c (lt_succ_self _)).mpr
  exact Classical.byContradiction fun z =>
    (h v hv).mp ((hv.neg (lt_succ_self _)).mpr z)

theorem impFalse (m : Free.Mask D W b p s)
    (h : Free.Forces p s (atom 3 a d) e False) :
    Free.Forces p s a e True ∧ Free.Forces p s d e False := by
  constructor
  · intro u ok
    obtain ⟨v,hv,keep⟩ := Free.extend m ok (S (atom 3 a d))
    apply iff_true_intro
    apply (keep a (lt_succ_self _)).mpr
    exact Classical.byContradiction fun z =>
      (h v hv).mp ((hv.imp (lt_succ_self _)).mpr fun k => (z k).elim)
  · intro u ok
    obtain ⟨v,hv,keep⟩ := Free.extend m ok (S (atom 3 a d))
    exact iff_of_false (fun z =>
      (h v hv).mp ((hv.imp (lt_succ_self _)).mpr fun _ =>
        (keep d (lt_succ_self _)).mp z)) id

theorem member (m : Free.Mask D W b p s)
    (h : Free.Forces p s (atom 1 i j) e True)
    (hx : Lookup e i x) (hy : Lookup e j y) : Names.mem x y := by
  have hit := Free.forcePos m ⟨i,j,.inr (.inl rfl)⟩ h
  exact (((m _ _ (.inl hit)).2.1 i j x y hx hy).2 rfl).1 hit

private theorem nextNe (i : M) : i ≠ S i := by
  intro h
  exact lt_irrefl _ (h ▸ lt_succ_self i : lt (S i) (S i))

theorem read (m : Free.Mask (names (num 0)) W b p s)
    (n : Nat) {z : M} (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (h : Free.Forces p s (KFailure.path n i) e True) : Route n x z := by
  induction n generalizing e i z with
  | zero => exact member m h hx hz
  | succ n ih =>
    have no := negTrue m h
    have hit := Free.forceNeg m ⟨S i,_,.inr (.inr rfl)⟩ no
    obtain ⟨u,du,_,v,hv,bad⟩ := ((m _ _ (.inr hit)).2.2 _ _ rfl).2 hit
    have parts := impFalse m bad
    have edge := member m parts.1 hv.1.1 (hv.1.2 i (nextNe i) z hz)
    have old := hv.1.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    exact ⟨u,du,ih old hv.1.1 (negFalse m parts.2),edge⟩

/-- A selector must permit members smaller than an already assigned
container. This is the only selector condition used to supply a path. -/
def Below (W : Choices M) :=
  ∀ j c e i z u, Lookup e i z → lt u z → Names.mem u z → W j c e u

theorem supply (below : Below W) (n : Nat) {z : M}
    (hx : Lookup e (num 0) x) (hz : Lookup e i z)
    (non : NonOrd x) (dz : Names.domain z (num 0)) (route : Route n x z) :
    Free.Positive (names (num 0)) W (KFailure.path n i) e := by
  induction n generalizing e i z with
  | zero => exact (Free.membership hx hz).1.mpr route
  | succ n ih =>
    obtain ⟨u,du,r,edge⟩ := route
    obtain ⟨v,hv⟩ := Choice.nextExists e (S i) u
    have old := hv.1.2 (num 0) (Ne.symm (succ_ne_zero i)) x hx
    have parent := hv.1.2 i (nextNe i) z hz
    have child := ih old hv.1.1 du r
    have mem : Free.Positive (names (num 0)) W (atom 1 (S i) i) v :=
      (Free.membership hv.1.1 parent).1.mpr edge
    have bad := Free.Intro.denyImp mem (Free.Intro.deny child)
    have small := Chains.climb (Chains.endpoint n non du r) dz edge
    have selected := below (S i)
      (atom 3 (atom 1 (S i) i) (negCode (KFailure.path n (S i)))) e i z u hz small edge
    exact Free.Intro.negate (Free.negativeAll du selected hv bad)

theorem actualBelow : Below (Choice.chart Tower.selector : Choices M) :=
  fun j c _ _ _ _ hz small edge => Paths.selectedBelow j c hz small edge

#print axioms negTrue
#print axioms impFalse
#print axioms read
#print axioms supply
#print axioms actualBelow
end LTF.RULES.LocalPaths
