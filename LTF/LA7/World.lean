import LTF.LA7.Transport

/-! Bring the same trial and the same quotient through the erasure.
The edge and its well-foundedness and bisimulation tests stay opaque. -/
namespace LTF.LA7.Transport
open Laver.Arith
open LaverReflection (T slot)
open LTF.Endpoint.Signs

variable {x x' y y' : T}

def Frames (f g : Frame) := ∀ i, Terms (f i) (g i)

private theorem unaryF {f g : Frame} (h : Frames f g) (r : Form 9) (a : Terms x x') :
    Forms (unary f r x) (unary g r x') := by
  intro k
  unfold unary
  rw [B.Internal.seqForm]
  apply congrArg (fun s => r.sub s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact a k
  · exact h j k

private theorem binaryF {f g : Frame} (h : Frames f g) (r : Form 10)
    (a : Terms x x') (b : Terms y y') :
    Forms (binary f r x y) (binary g r x' y') := by
  intro k
  unfold binary
  rw [B.Internal.seqForm]
  apply congrArg (fun s => r.sub s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact a k
  refine Fin.cases ?_ (fun l => ?_) j
  · exact b k
  · exact h l k

structure Worlds (w w' : World) : Prop where
  dom : ∀ {u u'}, Terms u u' → Forms (w.dom u) (w'.dom u')
  same : ∀ {u u' v v'}, Terms u u' → Terms v v' → Forms (w.same u v) (w'.same u' v')
  mem : ∀ {u u' v v'}, Terms u u' → Terms v v' → Forms (w.mem u v) (w'.mem u' v')

private theorem quotientF {f g : Frame} (h : Frames f g) (r : Form 10) :
    Worlds (quotient f r) (quotient g r) := by
  constructor
  · intro u u' a
    exact unaryF h (Endpoint.Raw.well r) a
  · intro u u' v v' a b
    exact binaryF h (Endpoint.Raw.sim r) a b
  · intro u u' v v' a b
    dsimp only [quotient]
    apply exF
    intro z z' c
    exact andF (binaryF h r c b) (andF (unaryF h (Endpoint.Raw.well r) c)
      (binaryF h (Endpoint.Raw.sim r) c a))

theorem bottomF (a : Terms x x') (b : Terms y y') : Worlds (bottom x y) (bottom x' y') := by
  unfold bottom
  apply quotientF
  intro i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => exact lit 0
  | ⟨3,_⟩ => exact a
  | ⟨4,_⟩ => exact b
  | ⟨j+5,_⟩ => exact keep (7-(j+5)) (by omega)

private def tested (u i : T) : Pred := fun n =>
  I.datum.trial.sub (Fin.cases (u n) (Fin.cases (i n) (fun j => slot (2 - j.val) n)))

private theorem testF (a : Terms x x') (b : Terms y y') :
    Forms (tested x y) (tested x' y') := by
  intro k
  unfold tested
  rw [B.Internal.seqForm]
  apply congrArg (fun s => I.datum.trial.sub s)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact a k
  refine Fin.cases ?_ (fun l => ?_) j
  · exact b k
  · exact keep (2-l.val) (by omega) k

theorem namesF {f g : World → Pred} (h : ∀ w w', Worlds w w' → Forms (f w) (g w')) :
    Forms (onNames f) (onNames g) := by
  unfold onNames
  apply allF
  intro u u' a
  have b := addT (addT (keep 0 (by decide)) (keep 1 (by decide))) (lit 1)
  exact impF (testF a b) (h _ _ (bottomF a b))

end LTF.LA7.Transport
